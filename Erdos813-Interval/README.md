# Erdős problem 813 at orders 18 through 22

**Result.** For every integer $18\le n\le22$, the minimum possible clique number of a graph in which every seven vertices contain a triangle is five. The argument combines a computational lower bound with a Lean-verified upper construction.

Restrict any qualifying graph with at least 18 vertices to 18 of them. The seven-vertex property survives, so the computation below forces a five-clique in the original graph. For the reverse bound, restrict the [22-vertex graph](../Erdos813-Finite/README.md) to any $n$ vertices. No restriction creates a six-clique. The exact result at 22 is also proved entirely in [Lean](../Erdos813-Finite/Exact813.lean).

Independent computation and exposition by MonMothma1ABY using Codex, 25 December 2026. The order-18 value was reported earlier. No claim of priority is made.

## The lower bound

The finite argument below tests whether a graph on 18 vertices can have both properties

* every seven vertices span a triangle
* no five vertices span a clique.

This independently checks the lower bound reported in Sections 3.5–3.8 of the [Erdős Problem a Day working report](https://www.erdosproblemaday.com/report/813) on 12 August 2026. The checker uses elementary graph generation and integer inequalities. It is separate from the Lean formalization.

## Choosing a neighborhood

Write $G$ for a hypothetical example. It contains no independent set of four. Otherwise the other fourteen vertices cannot have an independent triple, since the two independent sets together give seven triangle-free vertices. But $R(3,5)\le14$. Indeed, a triangle-free graph on nine vertices with no independent four has every degree at most three, and at least three by $R(3,3)\le6$ applied to the non-neighbors of each vertex. The degree sum would be odd. Hence $R(3,4)\le9$, and $R(3,5)\le9+5$ follows by the usual neighborhood recurrence.

Choose a vertex $x$ of maximum degree $m$, let $B$ be its neighborhood and let $Y$ be the other $17-m$ vertices. Then $\alpha(G[Y])\le2$. A nonadjacent pair has at most four common non-neighbors because they form a clique. Thus the two neighborhoods cover at least twelve vertices, so $m\ge6$ and a nonadjacent pair has at most $K=2m-12$ common neighbors. An adjacent pair has at most six common neighbors because this common neighborhood has no triangle.

It follows that $G[B]$ has maximum degree at most six, no clique of four, no independent four and no triangle-free seven-set. All four restrictions are hereditary. Generate the possible graphs by reversing the deletion of a minimum-degree vertex. The added vertex must have minimum degree after addition. Its neighborhood must contain no triangle, meet every independent triple and contain an edge of every triangle-free six-set. Check the degree bound too. Permuting vertex labels and merging identical adjacency arrays only removes duplicates. There are no admissible graphs on thirteen vertices, so there are none of larger order.

The same enumeration gives $h(13)\ge4$ directly. In an admissible graph on thirteen vertices with no clique of four, every neighborhood would be triangle-free, implying maximum degree at most six. An independent four would leave nine vertices containing no independent triple, contrary to $R(3,4)\le9$. This would put the graph in the empty order-thirteen family.

## Necessary inequalities

Fix one such neighborhood. At a search node let $H$ be the graph on $B$ and the vertices of $Y$ fixed so far, with $x$ implicit. Let $d$ be the number of vertices still to assign. For each such vertex $y$, its column is the subset $s=N(y)\cap V(H)$. Repetitions are permitted. At the root $|s|\le K$ because $x,y$ are nonadjacent. Throughout the search require that the column cannot create an independent four, a clique of five or a triangle-free seven-set with already assigned vertices. Include $x$ when testing these conditions.

For each column $s_i$ let $n_i$ be its multiplicity. Then $\sum_i n_i=d$. The following restrictions give inequalities of the form $\sum_{i\in I_r}n_i\le b_r$.

* Each vertex of $H$ has degree at most $m$.
* Each pair of vertices of $H$ has at most six common neighbors if adjacent, or at most $K$ otherwise. A nonadjacent pair has at most four common non-neighbors. Apply the latter restriction also to $x$ and any fixed vertex of $Y$.
* Among remaining vertices, common neighbors of any triangle in $H$ are independent and belong to $Y$, so there are at most two.
* Given a triangle-free five-set $q$ in $H$ or $H\cup\{x\}$, remaining vertices whose neighborhoods contain no edge of $q$ form a clique. Otherwise two of them extend $q$ to seven triangle-free vertices. There are at most four.

In the first two restrictions subtract the contributions from $H$ and $x$. A negative residual capacity proves impossibility. A zero capacity removes every column counted by that row.

## Verifying the search

For any nonnegative integer weights $w_r$, define $C=\sum_r w_r b_r$ and $a_i=\sum_{r:i\in I_r}w_r$. Then $\sum_i a_i n_i\le C$. In particular some used column has $d a_i\le C$. Another valid inequality directly bounds the remaining edges between $B$ and $Y$ by the unused degree capacity of $B$. The checker searches for weights yielding few eligible columns and recomputes the chosen coefficients and bound before branching. The heuristic need not find optimal weights.

Sort the columns by coefficient and branch on the least index used. It must satisfy $d a_i\le C$. All remaining vertices use this index or a later one. Preserve both possible adjacencies to the newly fixed vertex and repeat. A node with no eligible column is impossible. If any branch cannot be excluded, the checker stops with a nonzero exit status.

## Reproduction

Compile the single C++ source file with GCC. The run uses one CPU and needs no input files or additional libraries.

```sh
g++ -std=c++17 -O3 -march=native -Wall -Wextra check18.cpp -o check18
./check18
```

The checker reports adjacency-array counts. These can include isomorphic duplicates. Column $j$ in the depth breakdown counts neighborhoods excluded with exactly $j$ outside vertices fixed on the longest branch used, with $j$ starting at zero.

| $m$ | Tuples | 0 | 1 | 2 | 3 | 4 | 5 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 6 | 85 | 85 | 0 | 0 | 0 | 0 | 0 |
| 7 | 376 | 376 | 0 | 0 | 0 | 0 | 0 |
| 8 | 1984 | 1065 | 734 | 176 | 9 | 0 | 0 |
| 9 | 9476 | 1801 | 3326 | 3975 | 371 | 1 | 2 |
| 10 | 9878 | 92 | 960 | 2871 | 5822 | 133 | 0 |
| 11 | 661 | 0 | 6 | 352 | 302 | 1 | 0 |
| 12 | 22 | 0 | 0 | 22 | 0 | 0 | 0 |
| 13 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| Total | 22482 | 3419 | 5026 | 7396 | 6504 | 135 | 2 |

No branch required fixing more than five outside vertices. The full check excluded every case, proving $h(18)\ge5$ by finite computation. It finished in 10 minutes 22 seconds on a single CPU with GCC 13.3.0.

The SHA-256 digest of the checked source file is `3d6c373c6536d6cba52b67eece40c0b2da5b1c33354b5fc6decc436ed88f1354`.

