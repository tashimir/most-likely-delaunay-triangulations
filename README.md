# Finding most likely Delaunay triangulations of imprecise points is NP-hard

Reproducibility materials for the paper by [Pedro M. M. de Castro](https://orcid.org/0000-0002-9470-7458). This repository contains editable sources for the drawings in the manuscript, exact checks for the finite examples, the data and classifier for an experiment on four independent Gaussian sites, and a Lean formalization of the results in the folder `lean/`.

## Lean formalization

The module `lean/MostLikelyDelaunay/Results.lean` connects the results in the paper to their Lean declarations. See [the formalization guide](lean/README_FORMALIZATION.md) for the statement correspondence, the two classical hardness premises and the instructions for checking the proofs.

## Four-site probabilities

From the extracted directory, the following commands use the Python standard library to verify the rational probability bounds and recalculate frequencies and confidence intervals from the recorded counts.

```sh
python gaussian_sites/certificate.py
python gaussian_sites/summarize.py --check --output results/frequencies
```

The four centres and four noise scales are in `gaussian_sites/data/experiment.json`. Each scale has 40 independent batches of 100,000 configurations. The ten type identifiers encode unordered lists of labelled triangular faces. The rows of `batch_counts.csv` give counts for individual batches. The file `frequencies.csv` gives the reference probabilities estimated from those counts and their marginal Wilson intervals. The accompanying `confidence.json` summarizes the simultaneous and zero-count bounds. In the separate four-centre counterexample, exact rational arithmetic encloses each interior-site type probability in [0.0835, 0.0920] and each convex type probability in [0.1039, 0.1124].

To generate the 16 million configurations again, use a separate Python environment with NumPy 2.2.6, install CGAL 6.1.1 and Boost, and build the C++ classifier. Each configuration is classified twice, using CGAL and an independent implementation of exact orientation and incircle predicates on its binary64 coordinates. Use a little-endian host for the binary interface to the classifier. The generator uses NumPy PCG64 with `SeedSequence([20261025, 4, scale_index, batch_index])`. Both indices start at zero.

```sh
python -m pip install -r gaussian_sites/requirements-sampling.txt
cmake -S gaussian_sites -B build -DCMAKE_BUILD_TYPE=Release
cmake --build build --config Release
python gaussian_sites/sample.py --classifier build/classify --output results/sampling
python -c "from pathlib import Path; a=Path('results/sampling/batch_counts.csv'); b=Path('gaussian_sites/data/batch_counts.csv'); assert a.read_text().splitlines() == b.read_text().splitlines()"
```

On Windows with a multi-configuration generator, the executable is normally `build/Release/classify.exe`. A short build path helps MSBuild. For a quick run, append `--batches 1` to the sampling command and give it a separate output directory. Compare those four count rows with the records for batch zero in `gaussian_sites/data/batch_counts.csv`. For the full run, compare the regenerated counts and frequencies with the two files in `gaussian_sites/data/`.

To draw the four-site comparison from the archived frequencies, run the following command from the supplement root. It writes `results/figures/concrete_counterexample.pdf` and requires Python and pdfLaTeX.

```sh
python graphics/four_site_comparison/build.py gaussian_sites/data/frequencies.csv results/figures
```

## Scientific illustrations

Install Python 3.12, pdfLaTeX, Latin Modern, PGF/TikZ, the standalone and preview packages, and the scientific Python packages listed below. Run these commands in an environment separate from the sampling environment.

```sh
python -m pip install -r requirements.txt
python reproduce.py
```

The command writes the 16 external figures and standalone previews of the four embedded TikZ drawings to `results/figures/`. To build one group, use `python reproduce.py gaussian`, `contacts`, `hull` or `density`. The density illustration uses a 2,200-pixel raster.

The file `figure-references.json` lists each manuscript figure and the SHA-256 of its reference rendering at 144 dpi. With Poppler 26.11.0, `python check_figures.py` compares all 20 renderings. With another Poppler version, use `python check_figures.py --paper-figures PATH/TO/figures`. This command compares the external figures with the manuscript PDFs using the same renderer and matches the drawing instructions for the embedded figures against the manuscript sources.

| Scientific subject | Editable source | Output stem |
|---|---|---|
| Gaussian density graphs, a vertical section and dual adjacency | `graphics/gaussian_opening.py`, `graphics/ray_scene.py` | `gaussian_density_scene` |
| A four-site counterexample and observed Delaunay outcomes at different noise scales | `graphics/four_site_comparison/comparison.tex`, `graphics/four_site_comparison/build.py`, `gaussian_sites/data/frequencies.csv` | `concrete_counterexample` |
| New Delaunay adjacencies in three independent Gaussian realizations | `graphics/realizations.py` | `gaussian_realizations` |
| Gaussian quantile coupling along a coordinate | `graphics/quantile.tex` | `quantile` (embedded TikZ) |
| From a bar-visibility drawing to vertex cycles and the two contacts of an edge bridge | `graphics/vertex_chains_gauss.tex` | `vertex_chains_gauss` |
| Straight cells, corner cells and their shared site | `graphics/cell_geometry.tex` | `cell_geometry` (embedded TikZ) |
| Radial displacement and an inward shift | `graphics/radial_field.tex` | `radial_field` |
| A bridge and its two endpoint signs | `graphics/bridge_geometry.tex` | `bridge_geometry` |
| Radial displacements, diagonal choices and coupling scales for Gaussian sites | `graphics/local_cells_gauss.tex` | `local_cells_gauss` |
| Encoding adjacent vertices by diagonal phases (common t = 1/5) | `graphics/graph_encoding_gauss.tex` | `graph_encoding_gauss` |
| Completing a local diagonal choice | `graphics/completion.py` | `completion` |
| Truncated linear comparators for a common displacement | `graphics/probability_figures.py` | `bounded_responses` |
| Repairing a nonconstant cycle | `graphics/cycle_repair.tex` | `cycle_repair` (embedded TikZ) |
| Independent-set scores on the complete graph K4 | `graphics/k4_score.py` | `k4_score` |
| Local influence and the selection of two scales | `graphics/probability_figures.py` | `relative_coupling` |
| Repetition of the candidate list | `graphics/probability_figures.py` | `amplification` |
| Directional projection scales of elliptic noise | `graphics/elliptic_projections.tex` | `elliptic_projections` (embedded TikZ) |
| Radius encoding length at a given tail probability | `graphics/tail_encoding.py` | `tail_encoding` |
| A Gaussian boundary cap, the probe position and nested triangles under a change of scale | `gaussian_hulls/hull_caps.tex`, `gaussian_hulls/build_figures.py` | `hull_caps` |
| Open-edge weights and ideal hull probabilities relative to the target | `gaussian_hulls/hull_score.tex`, `gaussian_hulls/score_data.py`, `gaussian_hulls/build_figures.py` | `hull_score` |

## Checks of finite constructions

Run these commands from the supplement root with Python assertions enabled. They check the Gaussian probability bounds, the recorded count tables, the two cycle phases at a common scale, the changes in the radial tests, the geometry of nested Gaussian boundary caps and the labelled hull scores.

```sh
python gaussian_sites/verify.py --output results/checks
python cycle_contacts/check_bridges.py
python cycle_contacts/check_geometry.py
python cycle_contacts/check_cycle_phases.py
python cycle_contacts/check_radial_tests.py
python gaussian_hulls/check_nested_caps.py
python gaussian_hulls/check_examples.py
```

Third-party dependencies and attribution are listed in [DEPENDENCIES.md](DEPENDENCIES.md).
