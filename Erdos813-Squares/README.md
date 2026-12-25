# Erdős 813 on square orders

[Square813.lean](Square813.lean) proves the exact square-order statement in [mfmiami’s reduction, PR 170903](https://github.com/lefttosolve2/open-math-agents/pull/170903). For all sufficiently large $m$, there is a graph on $m^2$ vertices with no four-clique, no Moser spindle as a subgraph and independence number at most $32m$.

**Attribution.** The tenth-power construction and its stronger exponent are due to [Abhigita Kalaiyarasan and her team](https://erdosproblemaday.com/submission/228abt), who proved the upper bound for Erdős 813. [Matija Bucić and Benny Sudakov](https://arxiv.org/abs/2007.03667) proved the earlier lower estimate. The square-order transfer and the check against the labelled Left to Solve statement are by MonMothma1ABY using Codex, 25 December 2026. No priority is claimed for the underlying bound.

## The transfer

Choose the least integer $q$ with $m\le q^5$. For $q\ge2$, minimality gives $(q-1)^5<m$ and $q\le 2(q-1)$, hence $q^5\le32m$. The case $q=1$ follows from $m\ge1$. Once $m$ exceeds the fifth power of the construction threshold, $q$ is large enough.

The published construction gives a graph $G$ of order $q^{10}$ with independence number at most $q^5$, even after dropping the power saving. Restrict it to $m^2$ vertices. Every independent set on those vertices maps to an independent set in $G$.

A base edge $ab$ and two common neighbors $x,y$ form a pair of tips. The construction supplies a reflexive relation $T$ containing all such pairs. Adjacent vertices cannot both be related to a common tip. In a four-clique the two vertices opposite a base edge would be related to one another and one is related to itself. In the labelled spindle, the base edges are $12$ and $45$, the common tip is $0$, and the remaining tips $3$ and $6$ are adjacent. Either case contradicts the separation property. This argument allows extra edges.

## Verification

The external dependency is [the authors’ Lean archive, commit d6beb3d](https://erdosproblemaday.com/submission/228abt). It is not bundled here. The local build used Lean 4.33.1 and Formal Conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with tactic compatibility edits to the archive originally released for Lean 4.34.1. The two public reductions are from [open-math-agents at 7d4fa92](https://github.com/lefttosolve2/open-math-agents/tree/7d4fa92ca71aa8da62bd47e581131e8e0b435df9/reductions). Use the following module names when compiling them, in order.

| Reduction | Module |
| --- | --- |
| `Erdos813.erdos_813.variants.erdos_hajnal.R1` | `OMAReductions.R_Erdos813_erdos_813_variants_erdos_hajnal_R1` |
| `Erdos813.erdos_813.variants.erdos_hajnal.R1.H1.R1` | `OMAReductions.R_Erdos813_erdos_813_variants_erdos_hajnal_R1_H1_R1` |

With those modules, Mathlib, Formal Conjectures and `Lean813.Complete` built and on `LEAN_PATH`, run

```sh
LEAN_PATH="$PWD:$LEAN_PATH" lean -o Square813.olean Square813.lean
LEAN_PATH="$PWD:$LEAN_PATH" leanchecker -v Square813
```

The axiom report for `Square813.square_orders` lists only `propext`, `Classical.choice` and `Quot.sound`. The public source here is an integration proof that requires those imports. Left to Solve checks its own self-contained reduction separately.
