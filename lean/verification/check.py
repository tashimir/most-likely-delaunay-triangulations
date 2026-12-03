# Check the theorem inventory and axioms for "Which results are verified in Lean, and under which hypotheses?".

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


def public_theorems(content):
    scopes = []
    declarations = []
    depth = 0
    for raw_line in content.splitlines():
        visible = []
        i = 0
        while i < len(raw_line):
            if raw_line.startswith("/-", i):
                depth += 1
                i += 2
            elif depth and raw_line.startswith("-/", i):
                depth -= 1
                i += 2
            elif depth:
                i += 1
            elif raw_line.startswith("--", i):
                break
            else:
                visible.append(raw_line[i])
                i += 1
        line = "".join(visible).strip()
        scope = re.fullmatch(r"namespace\s+([\w.']+)", line)
        if scope:
            scopes.append(("namespace", scope[1]))
            continue
        section = re.fullmatch(r"(?:noncomputable\s+)?section(?:\s+([\w.']+))?", line)
        if section:
            scopes.append(("section", section[1]))
            continue
        end = re.fullmatch(r"end(?:\s+([\w.']+))?", line)
        if end:
            if not scopes:
                raise ValueError(f"Unmatched {line}")
            kind, name = scopes.pop()
            if end[1] and end[1] != name:
                raise ValueError(f"Scope mismatch: {line} closes {kind} {name}")
            continue
        declaration = re.match(r"^(?:@\[[^\]]*\]\s*)*(?:protected\s+)?(?:theorem|lemma)\s+([\w.']+)", line)
        if declaration:
            namespace = [name for kind, name in scopes if kind == "namespace"]
            declarations.append(".".join([*namespace, declaration[1]]))
    if depth or scopes:
        raise ValueError(f"Unclosed scopes {scopes} or block comments {depth}")
    return declarations


def main():
    parser = argparse.ArgumentParser(description="Compile the development in a fresh directory and check the axioms of its public theorems.")
    parser.add_argument("--lean", default="lean", help="Lean executable for the pinned toolchain")
    parser.add_argument("--report-dir", type=Path, help="Write the axiom report and verified source hashes")
    parser.add_argument("--jobs", type=int, default=1, help="Maximum independent proof modules compiled at once")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    root = Path(__file__).resolve().parents[1]
    sources = []
    dependencies = {}

    def visit(source):
        if source in sources:
            return
        content = (root / source).read_text(encoding="utf-8")
        dependencies[source] = [Path(*module.split(".")).with_suffix(".lean")
                                for module in re.findall(r"^import (MostLikelyDelaunay\.\w+)$", content, re.M)]
        for dependency in dependencies[source]:
            visit(dependency)
        sources.append(source)

    visit(Path("MostLikelyDelaunay.lean"))
    if set(sources[:-1]) != {f.relative_to(root) for f in (root / "MostLikelyDelaunay").glob("*.lean")}:
        raise SystemExit("Some proof modules are missing from the umbrella.")
    verification = Path("verification") / "Axioms.lean"
    expected = re.findall(r"^#print axioms (\S+)", (root / verification).read_text(encoding="utf-8"), re.M)
    public = set()
    for source in sources[:-1]:
        content = (root / source).read_text(encoding="utf-8")
        if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", content):
            raise SystemExit("Unexpected proof shortcut in " + str(source))
        public.update(public_theorems(content))
    if public != set(expected) or len(expected) != len(public):
        raise SystemExit("The audit list differs from the public theorem declarations: "
                         + str(public.symmetric_difference(expected)))
    permitted = {"propext", "Classical.choice", "Quot.sound"}
    env = os.environ.copy()
    env.update(LEAN_NUM_THREADS="1", RAYON_NUM_THREADS="1")
    version = subprocess.check_output([args.lean, "--version"], cwd=root, text=True)
    pin = (root / "lean-toolchain").read_text(encoding="utf-8").strip().split(":v")[-1]
    if "version " + pin + "," not in version:
        raise SystemExit("Expected Lean " + pin + ". Found " + version.strip())

    with tempfile.TemporaryDirectory(prefix="delaunay-lean-") as tmp:
        out = Path(tmp)
        (out / "MostLikelyDelaunay").mkdir()
        env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(out), env.get("LEAN_PATH")]))
        command = [args.lean, "-j1", "-DwarningAsError=true"]
        def compile_source(source):
            print("Checking", source, flush=True)
            subprocess.run(command + ["-o", (out / source).with_suffix(".olean"), source],
                           cwd=root, env=env, check=True)

        pending = list(sources)
        completed = set()
        running = {}
        with ThreadPoolExecutor(max_workers=args.jobs) as workers:
            while pending or running:
                for source in pending.copy():
                    if len(running) == args.jobs:
                        break
                    if completed.issuperset(dependencies[source]):
                        running[workers.submit(compile_source, source)] = source
                        pending.remove(source)
                if not running:
                    raise SystemExit("Cyclic dependency between proof modules")
                finished, _ = wait(running, return_when=FIRST_COMPLETED)
                for future in finished:
                    future.result()
                    completed.add(running.pop(future))
        audit = subprocess.check_output(command + [verification], cwd=root, env=env, encoding="utf-8")

    found = re.findall(r"'([^\n]+?)' depends on axioms: \[([^\]]*)\]|'([^\n]+?)' does not depend on any axioms",
                       audit, re.S)
    if {first or third for first, _, third in found} != set(expected) or len(found) != len(expected):
        raise SystemExit("The axiom report differs from the requested theorem list.\n" + audit)
    used = {name.strip() for _, names, _ in found if names for name in names.split(",")}
    if used - permitted:
        raise SystemExit("Unexpected axioms: " + ", ".join(sorted(used - permitted)))
    if args.report_dir:
        args.report_dir.mkdir(parents=True, exist_ok=True)
        (args.report_dir / "axioms.txt").write_text(audit, encoding="utf-8")
        manifest = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
        report = {
            "checked_at_utc": datetime.now(timezone.utc).isoformat(),
            "lean": version.strip(),
            "mathlib_revision": next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib"),
            "fresh_compilation": True, "warning_as_error": True,
            "public_theorems_inspected": len(expected), "transitive_axioms": sorted(used),
            "sources": {f.as_posix(): hashlib.sha256((root/f).read_bytes()).hexdigest() for f in sources},
        }
        (args.report_dir / "verification.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print("Verified", len(expected), "public theorems. Axioms:", ", ".join(sorted(used)))


if __name__ == "__main__":
    main()
