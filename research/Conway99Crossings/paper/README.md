# A lower bound for pairs of triangles in the Conway 99-graph problem

[Read the research note](../output/pdf/conway-crossings.pdf) · [中文说明](../README.zh.md) · [Integer certificate](../cycle/) · [Python](../cycle.py) · [C++20](../incidence/audit.cpp)

The [ten-page Chinese proof](../output/pdf/conway-grid105-zh.pdf) bounds the total by 105 grids for any number of red lines. [Its source](total/) builds the 15-row table from the two verifiers' common data. The [pointwise supplement](../output/pdf/conway-grid-bounds-zh.pdf) bounds the number through a vertex by eleven, and by ten if the vertex is on no red line. [Source](grids/).

The [eight-page Chinese supplement](../output/pdf/conway-four-lines-zh.pdf) proves the four-line obstruction and applies it to the bound `n ≥ 1284`. Its [source and build instructions](four/) are separate.

The 27-page paper proves the conditional bound `n ≥ 1272`. It includes the geometry, the coloring argument, the finite enumeration of partitions, the four-bit obstruction, all local tests and the final summation. The four integer tables are separate plain-text files. The references in the PDF link to the exact revision of the verifier used for the paper.

| Pages | Topic |
| --- | --- |
| 1–4 | The theorem, lines, grids and patch identities |
| 5–7 | Crossings, projection and ternary colorings |
| 8–11 | Link deficits, line charges and unused sides |
| 12–14 | Nineteen weighted points and twelve corners |
| 15–16 | Excluding an alternating cycle with binary words |
| 17–20 | The seven-line configurations |
| 21–24 | The certificate and its summation |
| 25–27 | Algorithms, two minimum-margin examples, commands and references |

## Reproduce the mathematics

From the parent directory run either check. Python 3.10 or later needs no packages. The C++ check uses a compiler with C++20 support. Both programs read the same integer tables. Neither needs a solver, a TeX installation or a network connection.

```sh
python -B cycle.py
```

```sh
cd incidence
g++ -O3 -std=c++20 audit.cpp -o audit
./audit --cycle
```

## Rebuild the paper

For typesetting only, install ReportLab for Python and use a TeX installation with pdfLaTeX, Latin Modern, the AMS packages, booktabs, geometry, graphicx, hyperref and xcolor. Run this command in the parent directory.

```sh
python -B paper/build.py
```

The script draws four vector figures, typesets the paper in a temporary directory and checks the final log for unresolved references and overfull boxes. It replaces the published PDF only after those checks pass. The third figure uses the actual adjacency lists of [resolution.py](../resolution.py). The other figures illustrate local choices. No complete 99-vertex graph is asserted to realize the configurations.
