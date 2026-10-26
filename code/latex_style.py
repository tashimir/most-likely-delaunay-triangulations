# Export figures with LaTeX typography and black labels.
from pathlib import Path
import subprocess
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
    if path.suffix.lower() == ".png" and path.with_suffix(".pdf").exists():
        subprocess.run(
            [
                "pdftoppm",
                "-singlefile",
                "-r",
                "200",
                "-png",
                str(path.with_suffix(".pdf")),
                str(path.with_suffix("")),
            ],
            check=True,
        )
        return
    return _save(self, filename, *args, **kwargs)


Figure.savefig = _latex_save
