# Construct the orthographic camera matrix for the Gaussian scene.
import numpy as np


def camera(elevation=36, azimuth=-63):
    e, a = np.radians([elevation, azimuth])
    return np.array(
        [
            [-np.sin(a), -np.cos(a) * np.sin(e), np.cos(a) * np.cos(e)],
            [np.cos(a), -np.sin(a) * np.sin(e), np.sin(a) * np.cos(e)],
            [0, np.cos(e), np.sin(e)],
        ]
    )
