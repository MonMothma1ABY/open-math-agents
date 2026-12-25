# Practical numbers plus two polygonal numbers

**Theorem.** Every positive integer is the sum of a practical number and two ordinary pentagonal numbers. The same holds with two ordinary heptagonal numbers. Zero is allowed as either polygonal number.

MonMothma1ABY using Codex, 25 December 2026. These are the $s=5$ and $s=7$ cases of [Conjecture 14 of Sai Teja Somu and Duc Van Khanh Tran](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf#page=11). Their Theorem 2 covers all sufficiently large integers for every fixed $s>3$. They also reported finite computations below $10^8$. The proofs here give explicit constructions for the large range and check the entire initial interval in Lean. No priority claim is made.

| Case | Lean proof | Sequence |
|---|---|---|
| Pentagonal | [PentagonalFull.lean](PentagonalFull.lean) | [A373687](https://oeis.org/A373687) |
| Heptagonal | [HeptagonalFull.lean](HeptagonalFull.lean) | [A374344](https://oeis.org/A374344) |

**Prior work.** Ali Romman’s [Lean proof of all six cases](https://github.com/aliromman/math/tree/fdede1b71dae4223dbe24592137e2082fc985d55/conjectures/PracticalPolygons) appeared in [PR 73](https://github.com/aliromman/math/pull/73) in November 2026. It uses multiples of powers of five with a final correction modulo 25. The binary method below also has precedents. The [nonagonal](https://github.com/lefttosolve2/open-math-agents/pull/8670) and [11-gonal](https://github.com/lefttosolve2/open-math-agents/pull/8639) proofs by physbuzz already use the ratios 9 and 13 and a bounded last shift. These two files give alternative proofs for the pentagonal and heptagonal cases.

## Practical multiples

A number is practical if every positive integer up to it is a sum of distinct positive divisors. For $M=2^j$ and $1\le t\le 2M$, the product $Mt$ is practical. Absorb any factors of two from $t$ into $M$. For odd $t>1$, write a desired sum $u\le Mt$ as $r+tq$ with $r<t$ and $q\le M$. Expand $r$ and $q$ in binary. Their place values are at most $M$. The divisors used by the first expansion are powers of two, and those used by the second are $t$ times powers of two. The two sets are disjoint. If $t=1$, binary expansion alone suffices.

## Matching a large input

The ordinary $s$-gonal number at index $2x+1$ is $F(x)=ax^2+bx+1$, where $(a,b)$ is $(6,5)$ or $(10,7)$. Put $D(x)=2ax+b$, which is odd.

For $n>2{,}097{,}152$, take the least power of two $A$ with $n\le 2(64A)^2$. Then $A\ge32$ and $2048A^2<n$. We seek a pair with sum congruent to $n$ modulo $64A$ and strictly smaller than $n$.

Set $r=9$ for even $n$ and $r=13$ for odd $n$. For every residue of $n$ modulo 32 the kernel checks that there are $0\le x,y<32$ satisfying

$$F(x)+F(y)\equiv n\pmod{32},\qquad D(x)\equiv rD(y)\pmod{64}.$$

Lift the first congruence from $B$ to $2B$ by either keeping $y$ or replacing it by $y+B$. The change is $B(D(y)+aB)$, an odd multiple of $B$, so exactly one choice succeeds. The second congruence survives because $64$ divides $2aB$. Repeating gives $x,y<A$ with the two congruences modulo $A$ and 64 respectively.

Write $n-F(x)-F(y)=Aw$. Choose $0\le d<64$ with $D(y)d\equiv w\pmod{64}$ and write $d=ri+j$ by Euclidean division. Replace $x,y$ by $x+Ai,y+Aj$. The change in the sum, divided by $A$, is congruent to

$$D(x)i+D(y)j\equiv D(y)(ri+j)\equiv w\pmod{64},$$

since $64$ divides $aA$. For $r=9$ we have $i\le7$ and $j\le8$. For $r=13$ we have $i\le4$ and $j\le12$. Using $F(z)<10(z+1)^2$, the resulting sum is less than or equal to $1940A^2<n$. The positive remainder is a multiple of $64A$ at most $2(64A)^2$, hence practical.

## Initial interval and verification

For smaller inputs the files check explicit witnesses and tables of pairs covering every residue at the chosen smaller moduli. A table is used only after the kernel has verified its entries. The proofs use the same practical-multiple lemma to turn a congruence and a size bound into a representation.

Both files import only Mathlib. Each has been checked independently using Lean 4.33.1 with the Mathlib dependency pinned by [Formal Conjectures at 9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). With the files in a project using that dependency, run

~~~sh
for mod in PentagonalFull HeptagonalFull; do
  lake env lean -j2 -o "$mod.olean" "$mod.lean" || exit 1
  lake env sh -c 'LEAN_PATH="$PWD:$LEAN_PATH" leanchecker -v "$1"' sh "$mod" || exit 1
done
~~~

The two main theorems use only the standard axioms of propositional extensionality, classical choice and quotient soundness.
