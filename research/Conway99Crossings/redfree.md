# At least 1,290 triangle pairs in the absence of red lines

[中文](redfree.zh.md) · [Bound of 1,284 allowing red lines](four.md) · [Vertex bound](density/README.md) · [17 local cases](redfree/bound_shapes.txt) · [Integer tables](redfree/) · [Python](redfree.py) · [C++20](incidence/audit.cpp)

Let $\Gamma$ be an $\operatorname{srg}(99,14,1,2)$. Call a triangle a line and an induced $3\times3$ rook graph a grid. Write $d_T$ for the number of grids containing line $T$, and call a line with $d_T=6$ red. Let $n$ count unordered pairs of vertex-disjoint triangles with exactly two joining edges. We prove

$$
\boxed{\text{If there are no red lines, then } n\ge1290.}
$$

Consequently a 99-graph with $n\le1287$ would contain a red line. Its 36 exterior neighbours would induce six disjoint triangular prisms. Each grid on the line supplies one prism. There is no edge between different prisms since each vertex of one already has its unique neighbour in the other grid on the red line.

The [twenty-line proof by hand](red_cube.md) gives $n\ge1350$ when a red line exists, excluding that possibility. Combined with the computation on this page this gives $n\ge1290$ unconditionally.

[Wu and Peng's preprint](https://doi.org/10.5281/zenodo.24834119) and [associated code v1.1.0](https://github.com/zxcipo753/conway99-symmetry-free-exclusions/tree/v1.1.0) report an exclusion of this six-prism configuration. Invoking that result removes the extra hypothesis here. The large computation in that work has not been independently replayed in this directory. The [bound of 1,284](four.md) allows red lines and can be checked separately.

## 1. Point and grid tests

Use the [weighted sum](balance.md), [corner products](products.md) and [local deficit enumeration](deficits.md). The point test uses the following restrictions in the order shown.

| Step | Representatives removed | Remaining |
| --- | ---: | ---: |
| Original point test | 0 | 587 |
| [Four lines cannot pairwise span grids](clique/README.md) | 100 | 487 |
| Hypothesis of no red lines | 33 | 454 |
| [A point is in at most eleven grids](density/README.md) | 33 | 421 |

We retain $e_p=11$ here even though the [eleven-grid test](density/eleven.md) also excludes it under this hypothesis. Only [17 extra local cases](redfree/bound_shapes.txt) are needed, each verified afresh by Sections 1–4 of the [deficit calculation](deficits.md). Sixteen are also in the [earlier list of 64](four/bound_shapes.txt). The new row `04 10 14 24 28 44 44 8` means that the seven indicated $(d_i,a_i)$ pairs force $\sum_{i\ni p} E_i\ge8$. There are two labelled complements for this row, six deficit tables and two tables passing the vector tests.

The grid test keeps all 350 original cell types. Retaining types that cannot occur can only decrease or preserve the minimum margin. The rewards of the old and new tables are never added together.

## 2. The count

The [coefficient table](redfree/bound_coefficients.txt) gives

$$
\alpha=100000000,\quad\beta=-798250814,\quad
\eta=11403416,\quad\tau=6432764,\quad Q=\eta+6\tau=50000000.
$$

The contraction multiplier is zero. With $g$ grids and $D=2(n-2079+9g)$, [equation (38)](interval.md) gives $QD>9\alpha g+99\beta$. Since $2Q=\alpha$, the terms involving $g$ cancel, leaving

$$
100000000(n-1287)>99\beta+100000000(2079-1287)=173169414.
$$

Thus $n>1288.73169414$. As $3\mid n$, this yields $n\ge1290$. By the [direct six-vertex count](four.md), under the same hypothesis there are at least $209286+1290=210576$ induced hexagons and at most $(4158-1290)/3=956$ induced triangular prisms.

## 3. Verification

First check the structural inputs in [Section 5 of the four-line theorem](clique/README.md) and [Section 6 of the vertex bound](density/README.md). Then use either route below in this directory. These commands check the count under the no-red-line hypothesis. They do not prove that hypothesis.

```sh
python3 -B redfree.py
cd incidence
g++ -O3 -std=c++20 audit.cpp -o audit
./audit --red-free
```

| Check | Python | C++20 |
| --- | ---: | ---: |
| Local cases | 17 | 17 |
| Labelled complements | 547 | 547 |
| Bidirectional deficit tables | 8,446 | 8,446 |
| After line tests | 201 | 201 |
| After vector tests | 177 | 177 |
| Lower bound on point margin | 704 | 4,165 |
| Templates passing the cell test | 3,081 | 3,081 |
| Minimum grid margin | 594 | 594 |

Python retains 6,910 labellings to collect the cell types and uses branch and bound to give a conservative lower bound on point margins. C++ discards the inapplicable graphs before its point test and reports the actual minimum among 313,090,870 assignments. Both checks use integer arithmetic without an optimizer.
