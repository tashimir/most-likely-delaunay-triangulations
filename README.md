# Most likely Delaunay triangulations

Reproducibility materials for *Finding most likely Delaunay triangulations of imprecise points is NP-hard*, by Pedro M. M. de Castro. The package reconstructs the scientific illustrations, verifies the finite examples and reproduces the four-site Gaussian sampling experiment. The catalogue identifies each subject by its scientific title, independently of manuscript numbering or publication venue.

## Check the finite examples and recorded frequencies

With Python 3.10 or later:

```sh
python certificate.py
python summarize.py --check
python -m pip install -r requirements.txt
python verify.py
```

The first two commands use the Python standard library. The probability certificate checks the centre geometry and derives the four-centre probability intervals using exact rational arithmetic. Machin's formula bounds pi; positive power series with geometric tail bounds enclose the arcsine and hyperbolic cosine. The intervals are `[0.0835, 0.0920]` for each interior-point triangulation and `[0.1039, 0.1124]` for each convex triangulation. The article supplies the probabilistic argument connecting these bounds to Gaussian sites.

`verify.py` checks the complete triangulations and hulls of the fifty-site scene and its three realizations, the two completions of the seven-site example, the ten four-site drawing configurations, and all sixteen subset scores for the complete graph K4. Orientation and empty-circle tests use exact integer arithmetic on the supplied finite coordinates. These are finite checks; the article's proofs establish the general results.

## Reconstruct the illustrations

Install the Python requirements, a LaTeX distribution with pdfLaTeX, Latin Modern, PGF/TikZ and standalone, and Poppler's `pdftoppm`. Then run:

```sh
python reproduce.py
```

This command reconstructs all fifteen subjects listed below. It renders the Gaussian surfaces from their equations and centres, builds the planar maximum-density image and exports PDF and PNG illustrations. No precomputed surface image is needed. Text uses LaTeX and Latin Modern. The surface renderer composites ray intersections in depth order, with level curves, meridian curves, projected centres and edges from the scene data.

Common drawings go to `results/figures/common/`. Layout-dependent drawings go to `results/figures/stacked/` and `results/figures/horizontal/`. The stacked density scene places the three-dimensional graph above its two sections. The horizontal scene puts all three views in a row. For the perturbation comparison, the stacked layout contains the centres and three realizations in a two-by-two arrangement; the horizontal layout contains the centres and the first two realizations in one row. The horizontal versions of the two decision-cell drawings also adjust their coordinate-unit size. All remaining illustrations are shared.

```sh
python reproduce.py --layout stacked
python reproduce.py --layout horizontal
python reproduce.py --reuse-surfaces
```

The default surface width is 3,400 pixels. A full reconstruction typically takes several minutes and a few gigabytes of memory. Use `--surface-width 800 --output results/preview` for a faster preview. `--reuse-surfaces` reuses completed surface images only when their scene, resolution and generating code match. Intermediate surface files are stored in `results/scene/`.

| Scientific subject | File stem | Generator and inputs |
|---|---|---|
| Gaussian density surfaces and planar triangulations | `gaussian_density_scene` | `code/gaussian_scene.py`, `ray_scene.py`, `xy_envelope.py`; `data/scene.json` |
| Four Gaussian centres whose triangulation is not most probable | `concrete_counterexample` | `code/concrete_example.py`; rational probability certificate |
| Delaunay triangulations under Gaussian perturbations | `gaussian_realizations` | `code/realizations.py`, `realizations_horizontal.py`; `data/scene.json` |
| Observed frequencies of the ten four-site triangulations | `four_site_types` | `code/four_site_plot.py`; sampling parameters and batch counts |
| Factorially many triangulations outranking the centres | `centre_rank` | `figures/common/centre_rank.tex` |
| Coordinatewise Gaussian quantile coupling | `quantile` | `figures/common/quantile.tex` |
| Encoding graph vertices by tangent-circle cycles | `vertex_chains` | `figures/common/vertex_chains.tex` |
| Decision cells and internal contacts | `cell_geometry` | `figures/common/cell_geometry.tex` |
| Diagonal choices at shared contacts | `local_cells` | `figures/common/local_cells.tex` |
| From a planar cubic graph to coupled decision cells | `graph_encoding` | `figures/common/graph_encoding.tex` |
| Completing a local diagonal choice to a full triangulation | `completion` | `code/mechanisms.py`; `data/completion.json` |
| Bounded responses in the contact expansion | `bounded_responses` | `code/mechanisms.py`; response formulas |
| Independent-set scores on the complete graph K4 | `k4_score` | `code/k4_score.py`; exact subset-score constants |
| Amplifying probability gaps | `amplification` | `code/amplification.py`; gap formulas |
| Tail decay and the bit length of a cutoff radius | `tail_encoding` | `code/mechanisms.py`; tail formulas |

`figures/figures.json` records titles, descriptions, sources, inputs and layout parameters. TikZ sources contain their construction coordinates. Scene and completion data include complete face and hull lists for independent geometric checking. Density heights are rescaled for display, with the transformation recorded in the generated metadata. The K4 values illustrate a quadratic objective and are not probabilities of triangulations. In the tail diagram, (Q) means that a radius with tail probability at most 2^(-s) can be encoded with polynomially many bits in s.

## Repeat the four-site sampling experiment

`data/experiment.json` gives four centres, four noise scales, ten complete triangulations and the seed scheme. A triangulation is encoded by its bounded triangular faces: indices `0,1,2,3` denote `A,B,C,D`, so `013|123` means faces `ABD` and `BCD`. Columns `T1` through `T10` follow the `types` list in that file. Each of forty batches per scale contains 100,000 configurations, giving 4,000,000 per scale and 16,000,000 in total.

Build the C++17 classifier with CGAL 6.1.1 and its development dependencies:

```sh
cmake -S . -B build -DCMAKE_BUILD_TYPE=Release
cmake --build build --config Release
python sample.py --classifier build/classify
```

For a multi-configuration Windows build, use `build/Release/classify.exe`. The binary stream uses little-endian IEEE-754 binary64 coordinates. The recorded experiment used Linux x86-64, GCC 11.4 and NumPy 2.2.6. Its generator is PCG64 with `SeedSequence([20261025, 4, sigma_index, batch_index])`, using zero-based indices. CGAL classifies each configuration; independent multiprecision integer predicates check its complete face list on those coordinates. Degeneracy or disagreement stops the program.

A small execution can check the installation:

```sh
python sample.py --classifier build/classify --batches 1 --samples-per-batch 1000 --output results/small
```

The program writes batch counts, parameters, frequencies and confidence bounds under the chosen output directory and resumes completed batches with matching parameters. Different batch or sample counts require a separate output directory. Individual coordinates are regenerated from the seeds; byte equality across software environments is not guaranteed.

## Statistical interpretation

`python summarize.py --check` recalculates forty frequencies and their confidence bounds from `data/batch_counts.csv`, compares them with `data/frequencies.csv` and writes the results to `results/`. For ideal independent Gaussian samples, the simultaneous 95% Hoeffding error over the forty frequencies is `sqrt(log(1600)/(2N))`. Wilson intervals are marginal 95% intervals. The zero-count bound uses a separate 95% family across the forty entries; the two simultaneous families do not jointly have a stated 95% guarantee.

The binary64 sampling and rounding error has no certified distributional bound. Zero observations therefore do not establish zero probability for the continuous Gaussian model. The recorded counts suffice to rebuild the empirical figure and recalculate all reported frequencies and confidence bounds. Repeating the full simulation is optional when reconstructing the illustrations.
