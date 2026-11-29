# Two exact counts of the nine-window boards

Both programs accept widths as command-line arguments. They use C++17 and read no data files. Neither contains expected counts, fitted polynomials, or a table of witnesses.

```sh
clang++ -O3 -std=c++17 -Wall -Wextra rows.cpp -o rows
./rows 4 5 6 7 8 9 10
clang++ -O3 -std=c++17 -Wall -Wextra cluster.cpp -o cluster
./cluster 10 11 12 13 14 15 16 17 18
```

## Row masks

Each row mask has a three-entry signature. Entry j counts occupied cells of the horizontal interval starting at j of length n−2. The first n−2 rows must have signature sum (5,5,5). The last two rows must have signatures equal to the first two rows in order. These three conditions are equivalent to all nine window counts. After appending a row, bitwise comparisons with vertical and horizontal neighbours verify every cell of the preceding row. The first and last rows receive separate boundary checks.

## Placement calculation

This implementation follows the mathematical cluster argument in [Mapika's writeup](https://github.com/Mapika/open-math-agents/blob/6623b45d87044837635cdaaac5919bac710692d3/research/nine-windows-sum-five/proof.md). It generates every translation class of finite sets with two to five cells connected by Manhattan steps of length at most two. On translation into the board, each occupied cell must have an occupied orthogonal neighbour. An empty cell adjacent to an occupied cell must have an empty orthogonal neighbour. Other empty cells satisfy the rule automatically. The nine exponents of each placement record its contributions to the nine windows.

A board splits uniquely into such placements at pairwise Manhattan distance greater than two. Indeed, if an empty cell lacks an empty neighbour, all its neighbours are in one placement because they are pairwise at distance at most two. Conversely, a zero isolated on a board with one placement cannot be filled by a compatible placement. This proves the decomposition both ways.

Work in the polynomial ring over the rationals, truncated at degree five in *each* of the nine variables. The multivariate sum Z over compatible subsets records all boards. In the formal logarithm of Z, before rectangular truncation, a disconnected multiset of placements has coefficient zero. Restrict to variables for the placements in that multiset. The compatible-subset sum factors across disconnected supports, and its logarithm adds. Repeated occurrences of the same placement are incompatible.

Every connected multiset of placements with at least six occupied occurrences has an exponent above five for widths at least 13. Select six occurrences along a spanning tree with Manhattan edge lengths at most two. The coordinate span is at most ten in each direction. An interval with integer span at most n−3 fits in one of the three intervals of length n−2. Thus one window contains all six occurrences, including multiplicities.

The same truncation holds from width 10. Partition the occurrences into connected components using edges of Manhattan length at most one, including edges of length zero between coincident occurrences. Each such component has at least two occurrences because every occupied cell has an orthogonal partner in its placement. Grow a connected collection of these components along a spanning tree, truncating the last component to just enough connected vertices, including its attachment point, to obtain six. This uses at most three components: before adding the last one there are at most five vertices, appearing in complete components of size at least two. A spanning tree of the selected six therefore has at most two edges of length two. Its total length is at most seven, so the six vertices fit a single window for n≥10.

It follows that twice the logarithm is twice the sum of single placements, minus the sum of ordered incompatible pairs of combined size at most five. This follows directly from the degree-one and degree-two coefficients of the logarithm. The C++ program accumulates this integer polynomial. For the derivative in any coordinate i, the identity 2Z′ = (2 log Z)′ Z then gives the exact recurrence

```
2 sᵢ [z^s]Z = Σ_{0<w≤s} wᵢ [z^w](2 log Z) [z^(s−w)]Z.
```

The recursion starts at [1]Z = 1 and memoizes 64,638 coefficients per width. The calculation checks nonnegativity, exact division, and signed 64-bit range. A 128-bit accumulator holds the products and sums. The nine exponents occupy four-bit lanes in a 64-bit word.

## Reproduced counts

| Width | Count |
| ---: | ---: |
| 4 | 0 |
| 5 | 235 |
| 6 | 9,716 |
| 7 | 43,201 |
| 8 | 125,064 |
| 9 | 290,427 |
| 10 | 583,948 |
| 11 | 1,060,251 |
| 12 | 1,783,944 |
| 13 | 2,829,619 |
| 14 | 4,281,852 |
| 15 | 6,235,203 |
| 16 | 8,794,216 |
| 17 | 12,073,419 |
| 18 | 16,197,324 |

These are C++ computations. A Lean submission also needs a kernel proof connecting the board count to a verified executable recurrence.
