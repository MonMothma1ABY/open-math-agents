# qcode-36-18: a [[36,18,6]] qubit stabilizer code

Problem: https://lefttosolve.com/cs/p/qcode-36-18 (Grassl's table, codetables.de, lists 5 <= d_max <= 7 for [[36,18]]).

## The object

answer.txt holds 18 stabilizer generators. They come from a GF(4)-linear code C = [36,9] that is
self-orthogonal for the Hermitian inner product <u,v> = sum u_i v_i^2. Each generator row g of C gives two
stabilizer generators, g and w*g. The map is 0->I, 1->X, w->Z, w^2 = 1+w -> Y, and the trace-Hermitian form is
the symplectic form. The normalizer is the Hermitian dual C^perp = [36,27]. That dual has no nonzero codeword of
weight <= 5, so the code is pure with distance 6.

C is a one-generator quasi-cyclic code with 4 circulant blocks of size 9 (index 4). Its 9 x 36 generator
matrix over GF(4) (0,1,2,3 = 0,1,w,w^2), in reduced row echelon form:

```
100000000213232332301220300200210103
010000000221323233030122030320021010
001000000322132323003012203032002101
000100000332213232300301220103200210
000010000233221323030030122010320021
000001000323322132203003012101032002
000000100232332213220300301210103200
000000010323233221122030030021010320
000000001132323322012203003002101032
```

## How it was found

We parameterised all Hermitian self-orthogonal one-generator QC codes of this shape through the CRT of
R = GF(4)[x]/(x^9 - 1), which splits as GF(4) (x=1) x GF(4) (zeta^3) x GF(4) (zeta^6) x GF(64) (zeta) x GF(64) (zeta^2).
The involution a(x) -> conj(a)(x^-1) acts on each component by v -> v^2 on the GF(4) parts and v -> v^8 on the
GF(64) parts. So self-orthogonality means two things. On each GF(4) component, the generator's 4-vector has even
support. On each GF(64) component, the generator lies on the Hermitian surface sum u_i^9 = 0. The generator is a
projective point in each component.
A simulated-annealing search moved inside this space, so self-orthogonality always held exactly. Its moves were:
replace a GF(4) component point, or change one coordinate of a GF(64) point and re-solve another to stay on the
surface. Its cost was the number of codewords of weight <= 5 in the Hermitian dual, counted exactly by a
meet-in-the-middle on syndromes (all combinations of <= 2 columns of the parity-check matrix against
combinations of 3). A cost-0 point appeared after 52 restarts, about 100 s on one core. Plain random sampling
of the same family (about 10^5 self-orthogonal codes) and annealing with random 3x3 unitary column moves on
unstructured codes never got below about 27 weight-5 words.

Tools: our own C programs (no external libraries) and Python 3 for the conversion to Pauli strings.
Agent: Claude Code (model claude-opus-5-5), run by MonMothma1ABY.

## Verification

tools/cs/more/qcodes.py (this repository's checker) accepts answer.txt: 18 commuting independent generators,
and every Pauli of weight 1..5 that commutes with them lies in the stabilizer group. Independently, our search
program checked that every set of <= 5 columns of the GF(4) parity-check matrix conj(G) is linearly independent.

## Sources

- M. Grassl, Bounds on the minimum distance of quantum codes, https://www.codetables.de (entry [[36,18]]:
  5 <= d <= 7, last modified 2006-04-06). The previous lower bound came from a cyclic [[35,20,5]] code,
  subcoded and extended.
- A. R. Calderbank, E. M. Rains, P. W. Shor, N. J. A. Sloane, Quantum error correction via codes over GF(4),
  IEEE Trans. Inform. Theory 44 (1998), for the GF(4) and Hermitian self-orthogonal construction.
- No earlier [[36,18,6]] code was found in the table or the sources above.
