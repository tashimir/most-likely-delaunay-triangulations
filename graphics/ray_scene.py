# In "Introduction", render translucent Gaussian graphs with depth-ordered ray intersections.
from pathlib import Path
import numpy as np
from PIL import Image


def camera(elevation=36, azimuth=-63):
    e, a = np.radians([elevation, azimuth])
    return np.array(
        [
            [-np.sin(a), -np.cos(a) * np.sin(e), np.cos(a) * np.cos(e)],
            [np.cos(a), -np.sin(a) * np.sin(e), np.sin(a) * np.cos(e)],
            [0, np.cos(e), np.sin(e)],
        ]
    )


def dashed_path(
    fragments,
    a,
    b,
    color,
    width_pt=0.36,
    alpha=0.75,
    on_pt=1.7,
    off_pt=1.35,
    t0=0.0,
    t1=1.0,
):
    a, b = (np.asarray(a, float), np.asarray(b, float))
    length = np.linalg.norm(((b - a) @ fragments.cam)[:2])
    points_per_unit = 6.25 * 72 / (fragments.extent[1] - fragments.extent[0])
    length *= points_per_unit
    if length < 1e-12:
        return
    period = (on_pt + off_pt) / length
    dash = on_pt / length
    for begin in np.arange(np.floor(t0 / period) * period, t1, period):
        left, right = (max(t0, begin), min(t1, begin + dash))
        if right > left:
            fragments.path(
                np.array([a + left * (b - a), a + right * (b - a)]),
                color,
                width_pt,
                alpha,
            )


def project(xyz, cam):
    return np.asarray(xyz) @ cam


class Fragments:
    def __init__(self, cam, extent, width, height):
        self.cam, self.extent = (cam, extent)
        self.width, self.height = (width, height)
        self.du = (extent[1] - extent[0]) / width
        self.dv = (extent[3] - extent[2]) / height
        self.parts = []

    def add(self, pixels, depths, colors, alphas):
        if len(pixels):
            self.parts.append(
                (
                    np.asarray(pixels, np.int32),
                    np.asarray(depths, np.float32),
                    np.broadcast_to(colors, (len(pixels), 3)).astype(np.float32),
                    np.broadcast_to(alphas, (len(pixels),)).astype(np.float32),
                )
            )

    def path(self, xyz, color, width_pt, alpha=1):
        pp = project(xyz, self.cam)
        xp = (pp[:, 0] - self.extent[0]) / self.du - 0.5
        yp = (self.extent[3] - pp[:, 1]) / self.dv - 0.5
        radius = width_pt * self.width / (6.25 * 72) / 2
        fragments = {}
        for k in range(len(pp) - 1):
            x0, y0, x1, y1 = (xp[k], yp[k], xp[k + 1], yp[k + 1])
            ix0, ix1 = (
                max(0, int(min(x0, x1) - radius - 1)),
                min(self.width, int(max(x0, x1) + radius + 2)),
            )
            iy0, iy1 = (
                max(0, int(min(y0, y1) - radius - 1)),
                min(self.height, int(max(y0, y1) + radius + 2)),
            )
            if ix0 >= ix1 or iy0 >= iy1:
                continue
            yy, xx = np.mgrid[iy0:iy1, ix0:ix1]
            vx, vy = (x1 - x0, y1 - y0)
            t = np.clip(
                ((xx - x0) * vx + (yy - y0) * vy) / max(vx * vx + vy * vy, 1e-18), 0, 1
            )
            coverage = np.clip(
                radius + 0.5 - np.hypot(xx - x0 - t * vx, yy - y0 - t * vy), 0, 1
            )
            active = coverage > 0
            ids = (yy[active] * self.width + xx[active]).ravel()
            z = pp[k, 2] + t[active] * (pp[k + 1, 2] - pp[k, 2]) + 1e-07
            local_alpha = (
                alpha
                if np.ndim(alpha) == 0
                else (1 - t[active]) * alpha[k] + t[active] * alpha[k + 1]
            )
            for pixel, dep, opacity in zip(ids, z, coverage[active] * local_alpha):
                old = fragments.get(int(pixel))
                if old is None or opacity > old[1]:
                    fragments[int(pixel)] = (dep, opacity)
        if fragments:
            ids = np.fromiter(fragments.keys(), np.int32)
            values = np.array(list(fragments.values()))
            self.add(ids, values[:, 0], color, values[:, 1])

    def dot(
        self,
        xyz,
        radius_pt,
        color,
        alpha=1,
        hollow=False,
        broken=False,
        foreground=False,
    ):
        p = project(xyz, self.cam)
        x = (p[0] - self.extent[0]) / self.du - 0.5
        y = (self.extent[3] - p[1]) / self.dv - 0.5
        radius = radius_pt * self.width / (6.25 * 72)
        x0, x1 = (max(0, int(x - radius - 1)), min(self.width, int(x + radius + 2)))
        y0, y1 = (max(0, int(y - radius - 1)), min(self.height, int(y + radius + 2)))
        yy, xx = np.mgrid[y0:y1, x0:x1]
        r = np.hypot(xx - x, yy - y)
        opacity = np.clip(radius + 0.5 - r, 0, 1) * alpha
        if hollow:
            opacity *= np.clip(r - radius * 0.45, 0, 1)
        if broken:
            angle = np.arctan2(yy - y, xx - x)
            opacity *= (angle + np.pi) % (np.pi / 2) < np.pi * 0.32
        active = opacity > 0
        ids = (yy[active] * self.width + xx[active]).ravel()
        self.add(
            ids,
            np.full(len(ids), 1000.0 if foreground else p[2] + 1e-06),
            color,
            opacity[active],
        )

    def image(self):
        ids = np.concatenate([p[0] for p in self.parts])
        dep = np.concatenate([p[1] for p in self.parts])
        rgb = np.concatenate([p[2] for p in self.parts])
        aa = np.minimum(np.concatenate([p[3] for p in self.parts]), 0.999999)
        order = np.lexsort((-dep, ids))
        ids, rgb, aa = (ids[order], rgb[order], aa[order])
        starts = np.r_[0, np.flatnonzero(np.diff(ids)) + 1]
        counts = np.diff(np.r_[starts, len(ids)])
        log = np.log1p(-aa.astype(np.float64))
        pref = np.r_[0, np.cumsum(log)]
        weight = np.exp(pref[:-1] - np.repeat(pref[starts], counts)) * aa
        premult = np.add.reduceat(rgb * weight[:, None], starts, axis=0)
        opacity = -np.expm1(np.add.reduceat(log, starts))
        rgba = np.zeros((self.width * self.height, 4), np.float32)
        rgba[ids[starts], :3] = premult / np.maximum(opacity[:, None], 1e-12)
        rgba[ids[starts], 3] = opacity
        return (
            Image.fromarray(
                np.uint8(np.clip(rgba.reshape(self.height, self.width, 4), 0, 1) * 255)
            ),
            len(ids),
        )

    def cap_surface_opacity(self, maximum):
        size = self.width * self.height
        optical = np.zeros(size, np.float64)
        for ids, depths, colors, alphas in self.parts:
            np.add.at(optical, ids, -np.log1p(-np.minimum(alphas, 0.999999)))
        limit = -np.log1p(-maximum)
        scale = np.minimum(1.0, limit / np.maximum(optical, 1e-30))
        self.parts = [
            (
                ids,
                depths,
                colors,
                -np.expm1(np.log1p(-np.minimum(alphas, 0.999999)) * scale[ids]).astype(
                    np.float32
                ),
            )
            for ids, depths, colors, alphas in self.parts
        ]
        opacity = -np.expm1(-np.minimum(optical, limit))
        return (
            opacity.reshape(self.height, self.width),
            int(np.count_nonzero(optical > limit)),
        )


def regularize_site_opacity(parts, width, x0, x1, y0, y1, radius):
    if radius <= 0 or not parts:
        return (parts, 0)
    ny, nx = (y1 - y0, x1 - x0)
    optical = np.zeros(ny * nx, np.float64)
    indices = []
    for ids, dep, col, alpha in parts:
        local = (ids // width - y0) * nx + (ids % width - x0)
        indices.append(local)
        np.add.at(optical, local, -np.log1p(-np.minimum(alpha, 0.999999)))
    original = (-np.expm1(-optical)).reshape(ny, nx)

    def extrema(a, axis, maximum):
        padding = [(0, 0), (0, 0)]
        padding[axis] = (radius, radius)
        padded = np.pad(a, padding, mode="edge")
        result = np.full_like(a, -np.inf if maximum else np.inf)
        operation = np.maximum if maximum else np.minimum
        for k in range(2 * radius + 1):
            sl = [slice(None), slice(None)]
            sl[axis] = slice(k, k + a.shape[axis])
            operation(result, padded[tuple(sl)], out=result)
        return result

    closed = extrema(
        extrema(extrema(extrema(original, 0, True), 1, True), 0, False), 1, False
    )
    for _ in range(3):
        for axis in [0, 1]:
            padding = [(0, 0), (0, 0)]
            padding[axis] = (1, 1)
            padded = np.pad(closed, padding, mode="edge")
            sl0 = [slice(None), slice(None)]
            sl1 = sl0.copy()
            sl2 = sl0.copy()
            sl0[axis] = slice(0, closed.shape[axis])
            sl1[axis] = slice(1, closed.shape[axis] + 1)
            sl2[axis] = slice(2, closed.shape[axis] + 2)
            closed = (
                padded[tuple(sl0)] + 2 * padded[tuple(sl1)] + padded[tuple(sl2)]
            ) / 4
    target = np.maximum(original, np.minimum(closed, 0.95))
    changed = int(
        np.count_nonzero((target - original > 0.0001) & (optical.reshape(ny, nx) > 0))
    )
    scale = -np.log1p(-target.ravel()) / np.maximum(optical, 1e-30)
    corrected = []
    for (ids, dep, col, alpha), local in zip(parts, indices):
        new_alpha = -np.expm1(np.log1p(-np.minimum(alpha, 0.999999)) * scale[local])
        corrected.append((ids, dep, col, new_alpha.astype(np.float32)))
    return (corrected, changed)


def projected_graph_bounds(sigma, h, level, cutoff, d):
    radius = cutoff * sigma
    lower = []
    upper = []
    for direction in d:
        values = {}
        for sign in [-1, 1]:
            knots = [0.0, radius]
            target = sigma / (abs(direction) * h) if direction else np.inf
            if sign * direction < 0 and target <= np.exp(-0.5):

                def residual(t):
                    return t * np.exp(-t * t / 2) - target

                for a, b in [(0.0, min(1.0, cutoff)), (1.0, cutoff)]:
                    if a >= b or residual(a) * residual(b) > 0:
                        continue
                    fa = residual(a)
                    for _ in range(60):
                        mid = (a + b) / 2
                        if fa * residual(mid) <= 0:
                            b = mid
                        else:
                            a = mid
                            fa = residual(mid)
                    knots.append(sigma * (a + b) / 2)
            vals = [
                sign * r
                - direction * h * (np.exp(-r * r / (2 * sigma * sigma)) - level)
                for r in knots
            ]
            values[sign] = (knots, vals)
        lower.append(min(values[-1][1]))
        upper.append(max(values[1][1]))
    return np.array(lower), np.array(upper)


def render(
    scene,
    out,
    stem="scene_soft",
    width=3000,
    elevation=35,
    h=0.085,
    cutoff=5.0,
    alpha=0.76,
    grazing=0.5,
    feather_width=1.5,
    power=0.27,
    cap=0.66,
    level=0.0,
    halo_radius_pt=1.0,
    plane_outline=0.32,
    plane_fill=0.12,
    section_alpha=0.94,
    guide_alpha=0.84,
    shade=0.32,
    tint_rgb=(0.12, 0.63, 0.35),
    plane_margin=0.006,
    section_levels=(0.05, 0.2, 0.4, 0.6, 0.8, 0.94),
    plane_rgb=(0.0, 1.0, 1.0),
    focus_rgb=(0.85, 0.12, 0.16),
    azimuth=-30,
    meridians=8,
):
    c = np.asarray(scene["centres"], float)
    sigma = scene["sigma"]
    edges = scene["centre_edges"]
    focus = [25]
    cam = camera(elevation, azimuth)
    shift = h * level
    if not level == 0:
        raise ValueError("The reference plane is the common zero plane.")
    section_radius = sigma * np.sqrt(-2 * np.log(section_levels[0]))
    d = cam[:2, 2] / cam[2, 2]
    local_lo, local_hi = projected_graph_bounds(sigma, h, level, cutoff, d)
    xy_lo = c.min(axis=0) + local_lo - plane_margin
    xy_hi = c.max(axis=0) + local_hi + plane_margin
    plane_xy = np.array(
        [
            [xy_lo[0], xy_lo[1]],
            [xy_hi[0], xy_lo[1]],
            [xy_hi[0], xy_hi[1]],
            [xy_lo[0], xy_hi[1]],
        ]
    )
    theta = np.linspace(0, 2 * np.pi, 180)
    circle = cutoff * sigma * np.c_[np.cos(theta), np.sin(theta)]
    clouds = []
    for centre in c:
        clouds.append(np.c_[centre + circle, np.full(len(circle), -shift)])
        clouds.append(np.r_[centre, h - shift][None, :])
    clouds.append(np.c_[plane_xy, np.zeros(4)])
    pp = project(np.vstack(clouds), cam)
    bounds = [
        float(pp[:, 0].min() - 0.006),
        float(pp[:, 0].max() + 0.006),
        float(pp[:, 1].min() - 0.006),
        float(pp[:, 1].max() + 0.006),
    ]
    height = int(round(width * (bounds[3] - bounds[2]) / (bounds[1] - bounds[0])))
    fr = Fragments(cam, bounds, width, height)
    du, dv = (fr.du, fr.dv)
    d = cam[:2, 2] / cam[2, 2]
    aa = np.dot(d, d) / (2 * sigma * sigma)
    zmin = h * np.exp(-cutoff * cutoff / 2)
    light = np.array([-0.4, -0.5, 0.768])
    light /= np.linalg.norm(light)
    for index, centre in enumerate(c):
        site_begin = len(fr.parts)
        cc = np.vstack(
            (
                np.c_[centre + circle, np.full(len(circle), -shift)],
                np.c_[centre + circle, np.full(len(circle), h - shift)],
            )
        )
        p = project(cc, cam)
        x0 = max(0, int((p[:, 0].min() - bounds[0]) / du) - 2)
        x1 = min(width, int((p[:, 0].max() - bounds[0]) / du) + 3)
        y0 = max(0, int((bounds[3] - p[:, 1].max()) / dv) - 2)
        y1 = min(height, int((bounds[3] - p[:, 1].min()) / dv) + 3)
        yy, xx = np.mgrid[y0:y1, x0:x1]
        u = bounds[0] + (xx + 0.5) * du
        v = bounds[3] - (yy + 0.5) * dv
        base = u[..., None] * cam[:2, 0] + v[..., None] * (cam[:2, 1] - cam[2, 1] * d)
        off = base - centre - shift * d
        bb = np.sum(off * d, axis=-1) / (sigma * sigma)
        radical = np.sqrt(np.maximum(bb * bb - 8 * aa, 0))
        z1 = np.clip((-bb - radical) / (4 * aa), zmin, h)
        z2 = np.clip((-bb + radical) / (4 * aa), zmin, h)
        knots = [np.full_like(bb, zmin), z1, z2, np.full_like(bb, h)]

        def f(z):
            return np.log(z / h) + np.sum((off + z[..., None] * d) ** 2, axis=-1) / (
                2 * sigma * sigma
            )

        tint = np.array(tint_rgb)
        if index == focus[0]:
            tint = np.array(focus_rgb)
        for low, high in zip(knots[:-1], knots[1:]):
            flo = f(low)
            fhi = f(high)
            endpoint = (np.abs(fhi) < 1e-13) & (high - low > 1e-12)
            active = ((flo * fhi < 0) | endpoint) & (high - low > 1e-12)
            if not np.any(active):
                continue
            lo, hi = (low[active].copy(), high[active].copy())
            active_off = off[active]
            flo = flo[active]
            for _ in range(25):
                mid = (lo + hi) / 2
                fm = np.log(mid / h) + np.sum(
                    (active_off + mid[:, None] * d) ** 2, axis=-1
                ) / (2 * sigma * sigma)
                left = flo * fm <= 0
                hi = np.where(left, mid, hi)
                lo = np.where(left, lo, mid)
                flo = np.where(left, flo, fm)
            zz = np.where(endpoint[active], high[active], (lo + hi) / 2)
            xy = active_off + zz[:, None] * d
            normal = np.c_[zz[:, None] * xy / (sigma * sigma), np.ones(len(zz))]
            normal /= np.linalg.norm(normal, axis=1)[:, None]
            col = np.clip(
                tint[None, :] * (1 - shade + shade * (normal @ light))[:, None], 0, 1
            )
            r = np.linalg.norm(xy, axis=1) / sigma
            feather = np.clip((cutoff - r) / feather_width, 0, 1)
            feather = feather * feather * (3 - 2 * feather)
            opacity = alpha * (zz / h) ** power * feather
            opacity *= np.abs(normal @ cam[:, 2]) ** grazing
            ids = (yy[active] * width + xx[active]).ravel()
            depth = (zz - shift) / cam[2, 2] - v[active] * cam[2, 1] / cam[2, 2]
            fr.add(ids, depth, col, opacity)
        corrected, count = regularize_site_opacity(
            fr.parts[site_begin:],
            width,
            x0,
            x1,
            y0,
            y1,
            max(0, int(round(halo_radius_pt * width / (6.25 * 72)))),
        )
        fr.parts[site_begin:] = corrected
    fr.cap_surface_opacity(cap)
    yy_all, xx_all = np.mgrid[0:height, 0:width]
    vv = bounds[3] - (yy_all + 0.5) * dv
    plane_depth = (-vv * cam[2, 1] / cam[2, 2]).ravel()
    uu = bounds[0] + (xx_all + 0.5) * du
    plane_points = uu[..., None] * cam[:2, 0] + vv[..., None] * (
        cam[:2, 1] - cam[2, 1] * d
    )
    inside = np.all((plane_points >= xy_lo) & (plane_points <= xy_hi), axis=-1)
    ids = np.flatnonzero(inside)
    fr.add(ids, plane_depth[ids], plane_rgb, plane_fill)
    for a, b in zip(plane_xy, np.roll(plane_xy, -1, axis=0)):
        fr.path(
            np.c_[np.array([a, b]), np.zeros(2)], [0.08, 0.6, 0.63], 0.36, plane_outline
        )
    step = 0.35
    amplitude = 0.72
    budget = 1 / 65535
    j = 1
    while True:
        rho = step * j
        k = float(np.exp(-rho * rho / 2))
        radius = sigma * rho
        circle_alpha = float(amplitude * np.exp(-rho * rho / 4))
        samples = max(96, int(np.ceil(np.pi / np.sqrt(2 * (du * 0.04) / radius))))
        angles = np.linspace(0, 2 * np.pi, samples + 1)
        for index, centre in enumerate(c):
            tint = 0.6 * np.array(focus_rgb if index in focus else tint_rgb)
            ring = centre + radius * np.c_[np.cos(angles), np.sin(angles)]
            begin = len(fr.parts)
            fr.path(np.c_[ring, np.full(len(ring), h * k)], tint, 0.34, circle_alpha)
            for t in range(begin, len(fr.parts)):
                ids, dep, col, al = fr.parts[t]
                keep = inside.ravel()[ids]
                fr.parts[t] = (ids[keep], dep[keep], col[keep], al[keep])
        first_omitted = amplitude * np.exp(-((step * (j + 1)) ** 2) / 4)
        ratio = np.exp(-step * step * (2 * (j + 1) + 1) / 4)
        tail_bound = len(c) * first_omitted / (1 - ratio)
        if tail_bound < budget:
            break
        j += 1
    if not (meridians >= 4 and meridians % 2 == 0):
        raise ValueError("A finite geometric or numerical check failed.")
    signed_r = np.linspace(-cutoff * sigma, cutoff * sigma, 501)
    rho = np.abs(signed_r) / sigma
    curve_z = h * np.exp(-rho * rho / 2)
    fade = np.exp(-rho * rho / 4)
    taper = np.clip((cutoff - rho) / feather_width, 0, 1)
    taper = taper * taper * (3 - 2 * taper)
    curve_alpha = 0.46 * fade * taper
    for index, centre in enumerate(c):
        tint = 0.6 * np.array(focus_rgb if index in focus else tint_rgb)
        for angle in np.arange(meridians // 2) * 2 * np.pi / meridians:
            direction = np.array([np.cos(angle), np.sin(angle)])
            curve = np.c_[centre + signed_r[:, None] * direction, curve_z]
            begin = len(fr.parts)
            fr.path(curve, tint, 0.28, curve_alpha)
            for t in range(begin, len(fr.parts)):
                ids, dep, col, al = fr.parts[t]
                keep = inside.ravel()[ids]
                fr.parts[t] = (ids[keep], dep[keep], col[keep], al[keep])
    for i, j in edges:
        a, b = np.c_[c[[i, j]], np.zeros(2)]
        dashed_path(fr, a, b, [0, 0, 0], 0.34, 0.88, on_pt=1.5, off_pt=1.45)
    for index, centre in enumerate(c):
        dashed_path(
            fr,
            [*centre, 0],
            [*centre, h - shift],
            [0.1, 0.1, 0.1],
            0.27,
            guide_alpha,
            on_pt=1.15,
            off_pt=1.35,
        )
        marker = focus_rgb if index in focus else [0, 0, 0]
        fr.dot([*centre, 0], 1.3 if index in focus else 1.05, marker, foreground=True)
    im, _ = fr.image()
    out = Path(out)
    out.mkdir(parents=True, exist_ok=True)
    im.save(out / (stem + ".png"))
    return {
        "focus": focus,
        "camera": cam.tolist(),
        "extent": bounds,
        "height_scale": h,
        "plane_polygon_xy": plane_xy.tolist(),
    }
