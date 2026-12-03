# Dependencies for Gaussian sampling and geometric illustrations

The code and calculations accompany the article. Each dependency is distributed separately under its own licence.

| Use | Software |
|---|---|
| Gaussian random numbers for the four-site counts | [NumPy](https://numpy.org/), version 2.2.6 with PCG64 |
| Triangulation of four binary64 sites and comparison with exact integer predicates | [CGAL](https://www.cgal.org/), version 6.1.1, and [Boost.Multiprecision](https://www.boost.org/libs/multiprecision/), using a C++17 compiler and CMake |
| Numerical plots and density rendering | [NumPy](https://numpy.org/) 2.5.5, [Matplotlib](https://matplotlib.org/) 3.11.2 and [Pillow](https://python-pillow.org/) 13.0.0 |
| Vector graphics and mathematical text | pdfLaTeX, [PGF/TikZ](https://ctan.org/pkg/pgf), [Latin Modern](https://ctan.org/pkg/lm), [microtype](https://ctan.org/pkg/microtype), [preview](https://ctan.org/pkg/preview), [standalone](https://ctan.org/pkg/standalone), and AMS math packages |
| Formal verification | [Lean](https://lean-lang.org/) 4.34.1 and [Mathlib](https://github.com/leanprover-community/mathlib4) at revision d13f23b723b8a846827a245b89c10fc7d3f11612, with the packages recorded in `lean/lake-manifest.json`, fetched by Lake |
