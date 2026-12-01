# Even cycle decompositions of odd circulants

Lean 4 / Mathlib formalization of two infinite families of cases of **Conjecture 5** of

> A. Diko and J. Mazák, *Even cycle decompositions of small regular graphs*,
> [arXiv:2611.41240](https://arxiv.org/abs/2611.41240) (30 November 2026).

The results below are partial: they do **not** settle Conjecture 5, not even for 4-regular
circulants (see [What remains open](#what-remains-open)).

## Background

An *even cycle decomposition* (ecd) of a graph partitions its edge set into cycles of even length.
Colour the cycles so that two cycles sharing a vertex receive different colours; a graph *admits a
k-ecd* if this is possible with k colours, and its *ecd index* is the least such k.

For a circulant `C_n(j_1, …, j_t)` (vertex set `ℤ/n`, `v` adjacent to `v ± j_i`) of odd order and
degree `4r`, every ecd needs at least `2r + 1` colours (each colour class of a `2r`-ecd would be a
spanning union of even cycles, impossible on an odd number of vertices).

**Conjecture 5 (Diko–Mazák).** For every `r ≥ 1`, every connected simple `4r`-regular circulant of
odd order has ecd index `2r + 1`, with the exception of `K_5`, which has no ecd.

Diko and Mazák prove it for many 4-regular circulants (their Theorem 19: `C_n(a, b)` with `a, b`
invertible mod `n` and `b a⁻¹`, `a b⁻¹` of equal parity), for `C_n(1, 2)` and `C_n(1, 3)`
(Theorem 20), for `C_n(1, 2, 3, 4)` (Theorem 22), for `K_{4n+1}` (Theorem 23), and for circulants
whose jumps pair up into suitable 4-regular factors provided `n > 36(r − 1)` (Corollary 24).

## Results

All three statements are proved in Lean with no `sorry` and only the standard axioms.

**Theorem 1** (`EcdCirculants.ecdIndexEq_of_hom`). Let `n` be odd and let `J` be a set of `2r ≥ 2`
jumps with `0 < j < n/2`. If `2r + 1` divides `n` and there is a `u` coprime to `2r + 1` such that
every jump is congruent to `u` or `−u` modulo `2r + 1`, then `C_n(J)` has ecd index `2r + 1`.

**Corollary** (`EcdCirculants.ecdIndexEq_four_regular_of_three_dvd`, the case `r = 1`). If `n` is
odd, `3 | n`, `0 < a < b < n/2` and `3 ∤ a`, `3 ∤ b`, then `C_n(a, b)` has ecd index 3.

**Theorem 2** (`EcdCirculants.ecdIndexEq_three_mul`). For every odd `m ≥ 3`, the circulant
`C_{3m}(1, m)` has ecd index 3.

The hypotheses do not assume connectivity, so the statements also cover disconnected circulants.

### New cases

As far as we can tell (literature search of 2 December 2026, see below), the following cases were
not previously known:

* Corollary: e.g. `C_15(1, 5)`, `C_21(1, 7)`, `C_33(2, 11)`: one jump is not invertible modulo `n`,
  so Theorem 19 of Diko–Mazák does not apply, and they are not `C_n(1, 2)` or `C_n(1, 3)`.
* Theorem 2 with `3 | m`, e.g. `C_27(1, 9)`, `C_45(1, 15)`, `C_63(1, 21)`, …: here neither
  Theorem 1 nor any 4-cycle-based argument applies. (We checked with a SAT solver that for
  `C_21(1,7)`, `C_27(1,9)`, `C_33(1,11)`, `C_39(1,13)`, `C_45(1,15)` there is no 3-ecd in which
  one colour class consists of 4-cycles `(x, x+a, x+a+b, x+b)` and the other two classes alternate
  between the two jumps at every vertex; the decompositions of Theorem 19 have exactly this
  shape.)
* Theorem 1 with `r ≥ 2` and `n ≤ 36(r − 1)`, e.g. `C_25(1, 4, 6, 9)` (`r = 2`, all jumps
  `≡ ±1 mod 5`), which lies outside the range of Corollary 24.

## Proofs in brief

**Lower bound** (`EcdCirculants.le_of_hasKEcd`). In a `2d`-regular graph every cycle through `v`
uses two of the `2d` edges at `v`, so `v` lies on exactly `d` cycles of any ecd, all of different
colours. With only `d` colours, every colour class is a spanning union of even cycles, so the
order is even.

**From local colourings to ecds** (`EcdCirculants.LocalColouring.hasKEcd`). Give each edge a class
in `{1, …, k}` and a bit, such that at every vertex each class is met by zero or by exactly two
edges, carrying different bits (Proposition 2 of Diko–Mazák). Each class then spans a graph of
maximum degree 2 whose components are cycles; the bit alternates along each cycle, so the edges
with bit 1 form a perfect matching of the cycle, which therefore has even length.

**Theorem 1.** Let `φ(v) = u⁻¹ v mod (2r + 1)`, well defined because `2r + 1 | n`; then
`φ(j) = ±1` for every jump. Number the jumps `j_0 < … < j_{2r−1}` and pair `j_{2p}` with
`j_{2p+1}`. Give the edge `{v, v + j_i}` the class `φ(v) + 2⌊i/2⌋ + [φ(j_i) = 1]` and the bit
`i mod 2`. At a vertex `v`, the forward and backward edges of `j_i` then lie in the classes
`φ(v) + 2⌊i/2⌋` and `φ(v) + 2⌊i/2⌋ + 1`, one each. So the two jumps of pair `p` put exactly one edge
of each bit into each of these two classes, and the class `φ(v) + 2r` is not used at `v`.

**Theorem 2.** Write the vertices of `C_{3m}(1, m)` as `x + m t` with `0 ≤ x < m`, `t ∈ {0, 1, 2}`.
The `m`-jumps form triangles `{x, x + m, x + 2m}`, and the 1-jumps join column `x` to column `x + 1`
(and column `m − 1` to column `0` one level up). A colour `c ∈ {0, …, 5}` stands for class `⌊c/2⌋`
and bit `c mod 2`. The forward edges at `x + m t` get the colours

| column type | `x` | 1-jump, `t = 0, 1, 2` | `m`-jump, `t = 0, 1, 2` |
|---|---|---|---|
| 0 | `0` | 1, 5, 3 | 0, 4, 5 |
| 1 | odd, `1 ≤ x ≤ m − 4` | 0, 3, 4 | 4, 2, 5 |
| 2 | even, `2 ≤ x ≤ m − 3` | 1, 5, 3 | 4, 2, 5 |
| 5 | `m − 2` | 2, 4, 1 | 3, 2, 0 |
| 6 | `m − 1` | 1, 2, 4 | 3, 5, 0 |

The local condition at a vertex depends only on the types of its column and of the previous column
and on `t`; there are seven possible pairs of types, and each of the 21 cases is checked by
`decide`. The table comes from a SAT-solver colouring of `C_21(1, 7)` that is periodic of period
two in its middle columns, so that the middle columns can be repeated (the strip-insertion method
of Diko–Mazák's Theorem 20, here made explicit).

## Formal verification

| | |
|---|---|
| Lean | `leanprover/lean4:v4.33.1` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` (tag `v4.33.1`) |
| Build | `lake exe cache get && lake build` |
| Axioms | `lake env lean scripts_axioms.lean`: `propext`, `Classical.choice`, `Quot.sound` only |
| CI | a GitHub Actions workflow is provided in `ci/lean.yml` (copy it to `.github/workflows/` to enable it) |

The ecd index is formalized as in the paper (`EcdCirculants/Defs.lean`): a `k`-ecd is a finite
family of closed walks that are cycles (`SimpleGraph.Walk.IsCycle`) of even length, such that every
edge lies on exactly one of them, together with a colouring by `Fin k` in which cycles of the same
colour share no vertex. `EcdIndexEq G k` states that `G` admits a `k`-ecd and that every `k'`-ecd
has `k ≤ k'`. Circulants are Mathlib's `SimpleGraph.circulantGraph` on `ZMod n`.

| File | Content |
|---|---|
| `Defs.lean` | k-ecds and the ecd index |
| `Local.lean` | local colouring ⇒ k-ecd (Proposition 2, one direction) |
| `LowerBound.lean` | parity lower bound for odd-order regular graphs |
| `Circulant.lean` | colouring circulants by forward edges; framework theorem |
| `Homomorphism.lean` | Theorem 1 |
| `Triangles.lean` | Theorem 2 |
| `Main.lean` | the corollary for `r = 1` |

## Computational evidence for the 4-regular case

`computations/` contains the Python scripts (OR-Tools CP-SAT) used during the research. They are
not part of the formal proof.

* `ecd3.py`: a SAT model of Proposition 2 (k-ecd colourings). For `7 ≤ n ≤ 31`, every connected
  4-regular circulant of odd order not covered by Theorems 19–20 of Diko–Mazák has a 3-ecd
  (`census_uncovered_n7_31.txt`, 206 graphs).
* `parity.py`, `residual.py`: for `33 ≤ n ≤ 99`, every connected 4-regular circulant `C_n(a, b)`
  of odd order is covered by Theorem 19 of Diko–Mazák (6590 graphs), by Theorem 1 (1659), by
  Theorem 2 (87), by the 4-cycle construction described below (9787), or has a 3-ecd found by the
  SAT model (78, all of the form `C_{3m}(3c, m)`) (`coverage_n33_99.txt`).
* `verify.py`, `strip.py`, `base7.json`: independent numerical checks of the colourings of
  Theorems 1 and 2, and the computation of the base colouring of `C_21(1, 7)`.

Together: **every connected 4-regular circulant of odd order `n` with `7 ≤ n ≤ 99` has ecd
index 3.** This part is computational evidence only; it is not formally verified.

## What remains open

For 4-regular circulants, the cases covered neither by Diko–Mazák nor by the results above are:
`C_n(a, b)` with `a, b` invertible modulo `n`, `b a⁻¹` and `a b⁻¹` of different parity, and
`3 ∤ n` or `3 | ab`; and `C_n(a, b)` with a non-invertible jump that is not of the forms covered
here. A natural generalisation of Theorem 19 (one colour class made of several disjoint 4-cycles,
the other two classes alternating between the two jumps, which leads to a linear system over
`GF(2)`) handles every such case with `33 ≤ n ≤ 99` except the family `C_{3m}(3c, m)`; a uniform proof
is still missing. For `r ≥ 2` the conjecture remains open beyond Theorem 1 and Diko–Mazák's results.

## Literature search

We searched arXiv, the web, GitHub code search, `google-deepmind/formal-conjectures` and the
Left to Solve problem board on 1–2 December 2026 for earlier work on ecds of circulants and found
none beyond Diko–Mazák. Some related papers (e.g. on `H`-colourings of 4-regular graphs by
Malnegro, Ozeki and others, and a PhD thesis of Molinari) could not be read in full. Please open an
issue if these results are already known.

## How this was produced

The mathematics, the computations and the Lean code were produced by an AI system (Claude, by
Anthropic) working under the direction of the repository owner. The Lean kernel has checked every
proof, but the informal text has not been reviewed by a human expert in the area. The faithfulness
of the formal definitions to the paper is discussed above; please report any discrepancy.

## References

* A. Diko and J. Mazák, *Even cycle decompositions of small regular graphs*, arXiv:2611.41240,
  and the references therein.

## License

Apache License 2.0 (see `LICENSE`).
