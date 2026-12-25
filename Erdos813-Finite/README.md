# Erdős 813 at 22 vertices

**Theorem.** Among all simple graphs on 22 vertices in which every seven vertices contain a triangle, the minimum possible clique number is exactly five.

**MonMothma1ABY**, using Codex (GPT-6), 25 December 2026. The complete Lean proof is in [Exact813.lean](Exact813.lean). Its final theorem is $h(22)=5$, using the definition of $h$ in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/813.lean).

## A graph attaining five

Take the vertices modulo 22. Join two vertices when their circular distance belongs to $\{1,2,3,4,6,7,8\}$. Vertices 0 through 4 form a clique. The Lean proof rules out both a clique of size six and a triangle-free set of size seven. It proves that the subset search is complete, then evaluates it in the kernel. An independent direct check finds 154 edges and 440 triangles.

## Why every such graph contains a five-clique

Suppose instead that $G$ is an example on 22 vertices with no five-clique. Its complement $F$ has independence number at most four. Every seven vertices of $F$ contain an independent triple.

We use the elementary fact that a triangle-free graph with independence number at most $k$ has at most $0,2,5,8,13$ vertices for $k=0,1,2,3,4$, respectively. To see this, choose a vertex. Its neighbors form an independent set. Its remaining nonneighbors have independence number at most $k-1$. The recursion initially gives nine for $k=3$, but equality would make every degree three, impossible on nine vertices.

In particular $F$ contains no $K_4$. Otherwise the remaining 18 vertices must be triangle-free, since a disjoint triangle and a four-clique together contain no independent triple. This contradicts the bound of 13.

### Common neighborhoods

Work in $F$. At a vertex $v$, let $D=N(v)$ and let $X$ consist of its nonneighbors other than itself. Write

$$d_v=|D|,\qquad m=|X|=21-d_v,\qquad r_v=d_v-9,\qquad p_v=\max(r_v,0).$$

For $x\in X$ put $S=N(v)\cap N(x)$, $s=|S|$ and $w=e(F[S])$. Here $w$ counts undirected edges. The Lean file counts both orientations and doubles the corresponding formulas.

The common nonneighbors of $v,x$ other than these two vertices cannot contain an independent triple, since it would extend to an independent five-set. There are at most six such common nonneighbors. Counting the union of the two neighborhoods gives

$$s\le d_v+d_x-14=4+r_v+r_x.$$

If $w=0$, we also have $s\le4$. The graph on $D$ is triangle-free and its maximum degree is at most four. Mantel's bound $w\le s^2/4$ for $s\le7$, and the degree bound $w\le2s$ for $s\ge8$, give

$$w\le4+3(p_v+p_x).$$

Indeed $s\le4$ gives $w\le4$, while for $s\ge5$ the indicated estimates imply $w\le3s-8$.

### Intersecting edges

For fixed $v$ let $H,T,B$ be the subsets of $X$ where $w$ is at least $1,3,4$, respectively. Denote their sizes by $a,c,b$. Call an edge of $F[S]$ a supporting edge for $x$.

If $x,y\in H$ are adjacent, a supporting edge for $x$ and one for $y$ must intersect. Otherwise they give two disjoint triangles with $x$ and $y$. Among these six vertices together with $v$, the only possible independent triple is $v,x,y$, which fails because $xy$ is an edge. The supporting edges cannot coincide either, since this would give a four-clique.

Write the two edges as $ij$ and $ik$. Vertex $k$ is not adjacent to $x$, since otherwise $x,y,i,k$ form a four-clique. Every supporting edge for $x$ must meet $ik$, hence contains $i$. The same holds for $y$. The two families have distinct leaves, so their total size is at most the degree of $i$ in $F[D]$, at most four.

Furthermore $F[H]$ is triangle-free. A triangle in $H$ would give three distinct pairwise intersecting edges of $F[D]$. They must have a common endpoint, because $F[D]$ is triangle-free. That endpoint and the triangle would form a four-clique.

It follows that $T$ is independent and all members of $B$ are isolated in $F[H]$. Any independent set in $X$ extends by $v$, so $b\le c\le3$. The triangle-free graph on $H\setminus B$ has independence number at most $3-b$. The elementary bounds give $a\le8,6,4,3$ when $b=0,1,2,3$, respectively. In particular $3a+5b\le24$.

### Two counts

Sum $2s+w$ over ordered nonadjacent pairs $(v,x)$ of distinct vertices. For an edge $vu$, let $t_{vu}=|N(v)\cap N(u)|$. With the sums on the right over oriented edges,

$$\sum_{v,x} s=\sum_{vu}(d_u-1-t_{vu}),\qquad
\sum_{v,x} w=\sum_{vu}\binom{t_{vu}}2.$$

The first identity counts length-two paths with nonadjacent endpoints. The second counts an edge with two distinct common neighbors. Those neighbors must be nonadjacent by the four-clique exclusion. We may order the two common neighbors or orient the edge, giving the same count. Using $\binom t2\ge2t-3$ for integer $t\ge0$ gives

$$\sum_{v,x}(2s+w)\ge\sum_v d_v(2d_v-5).$$

For an upper estimate let $[P]$ denote the indicator of $P$. For each ordered nonedge,

$$2s+w\le 8+r_v+r_x+[x\in H](2+r_v+r_x)+[x\in T]+[x\in B](1+3p_v+3p_x).$$

When $w=0$, add the two bounds on $s$. Otherwise double the common-neighborhood bound and use the weight thresholds. Since all three membership tests are symmetric in $v,x$, summing gives the upper bound $\sum_v U_v$ where

$$U_v=(8+2r_v)m+(2+2r_v)a+c+(1+6p_v)b.$$

Write $r=r_v$ and $m=12-r$. In all cases $U_v<d_v(2d_v-5)$.

* If $r\le-1$, the coefficient of $a$ is nonpositive. The last three terms sum to at most six. The gap is at least $4r^2+15r+15>0$.
* If $r=0$, then $3a+5b\le24$ and $c\le3$ give $U_v\le115<117$.
* If $r\ge1$, use $3a+5b\le24$ and $b\le3$ to get $(2+2r)a+(1+6r)b\le9+24r$. The gap is at least $4r^2-9r+9>0$.

This contradicts the lower count. Therefore every qualifying graph contains a five-clique, proving the theorem.

## Reproduction and related work

Use Lean 4.33.1 with a built Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Copy the single file into that checkout and run

```sh
lake env lean -o Exact813.olean Exact813.lean
lake env sh -c 'LEAN_PATH="$PWD:$LEAN_PATH" leanchecker -v Exact813'
```

The axiom report for `Order22.h22_exact` lists only `propext`, `Classical.choice` and `Quot.sound`.

[Matija Bucić and Benny Sudakov](https://arxiv.org/abs/2007.03667) studied the complementary formulation and the forbidden configurations in Lemma 3.6. [Erdős Problem a Day](https://www.erdosproblemaday.com/report/813) gives earlier finite computations through order 18. Its order-18 lower bound is independent of the proof here. [Abhigita Kalaiyarasan and her team](https://erdosproblemaday.com/submission/228abt) gave the asymptotic upper estimate. This note concerns a single finite order and makes no claim of priority for the value or the construction.
