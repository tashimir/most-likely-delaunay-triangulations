# In "Finding most likely Delaunay triangulations of imprecise points is NP-hard", set the typography of the Gaussian and probability diagrams.
from pathlib import Path
import matplotlib as mpl
from matplotlib.figure import Figure
from matplotlib.text import Text

mpl.rcParams.update(
    {
        "pgf.texsystem": "pdflatex",
        "pgf.rcfonts": False,
        "pgf.preamble": "\\usepackage[T1]{fontenc}\\usepackage{lmodern}\\usepackage{amsmath,amssymb}",
        "font.family": "serif",
        "font.serif": [],
        "text.usetex": False,
    }
)
_save = Figure.savefig


def _latex_save(self, filename, *args, **kwargs):
    for label in self.findobj(match=Text):
        label.set_color("#000000")
    path = Path(filename)
    if path.suffix.lower() == ".pdf":
        kwargs["backend"] = "pgf"
        return _save(self, filename, *args, **kwargs)
    return _save(self, filename, *args, **kwargs)


Figure.savefig = _latex_save
