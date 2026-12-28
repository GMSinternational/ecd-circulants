# Even cycle decompositions of odd circulants

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24753741.svg)](https://doi.org/10.5281/zenodo.24753741)
[![Lean build](https://github.com/GMSinternational/ecd-circulants/actions/workflows/lean.yml/badge.svg)](https://github.com/GMSinternational/ecd-circulants/actions/workflows/lean.yml)

English · [日本語](README.ja.md)

The DOI above always points to the latest version. Version 0.8.0 has the DOI [10.5281/zenodo.25559231](https://doi.org/10.5281/zenodo.25559231).

This repository proves, in Lean 4 with Mathlib, several cases of **Conjecture 5** of

> A. Diko and J. Mazák, *Even cycle decompositions of small regular graphs*,
> [arXiv:2611.41240](https://arxiv.org/abs/2611.41240) (30 November 2026).

The main results are proofs of Conjecture 5 for `r = 2` (Theorem 10) and for `r = 3` (Theorem 14). For `r ≥ 4` we establish some of the cases. We also show that, for every `r`, a property slightly stronger than Conjecture 5 is reduced to a check for finitely many `n` (Theorem 15). It follows that Conjecture 5 for `r = 4` holds for all odd `n ≥ 9·2^147`. For a block in a small subgroup and pairs, we give a sufficient condition in terms of the orders alone (Theorem 16).

The relation to other work published earlier is as follows (updated 28 December 2026).

- **The whole 4-regular case (`r = 1`)** was proved in Lean by tomato414941 ([circulant-even-cycle-decompositions](https://github.com/tomato414941/circulant-even-cycle-decompositions), published 1 December 2026, 15:47 UTC), about one hour before this repository. Our Corollary and Theorem 2 are special cases of it.
- **Theorems 4, 5 and 6** are contained in results that the same author later proved in [tomato414941/truth-mines](https://github.com/tomato414941/truth-mines) (pull requests #25 of 10 December and #235 of 12 December). We published Theorems 4 to 6 from 14 to 17 December without knowing them, and found the two pull requests on 20 December.
- **Theorem 3** (published 2 December) and **Conjecture S** (stated 2 December), which says that a single 4-cycle suffices as the third class, were published before truth-mines #25. #25 extends Theorem 3 and proves Conjecture S.
- **The whole case `r = 2`** was proved in writing by chronoai-shining, published on 21 December ([issue #2 at lean4human](https://github.com/lean4human/L4H-20261211-101748-3AA1-OddOrderCirculantEvenCycleDecompositionIndex/issues/2)), two days before Theorem 10 (23 December).
  - That proof uses the colourings of truth-mines #25 and the certificates of this repository for `n ≤ 63`. Some of its lemmas, such as the case distinction on the orders, are checked in Lean.
  - We obtained Theorem 10 independently of that proof, and found it on 24 December. The README of 23 December and v0.8.0 stated that no other work containing the whole case `r = 2` had been found; this was an error caused by an oversight in our search.
- Our search up to 28 December found no other work containing the following parts:
  - a Lean proof of the whole case `r = 2` (Theorem 10);
  - the whole case `r = 3` (Theorem 14), and Theorems 11 and 12, which use blocks of more than two jumps;
  - Theorem 15, which reduces every `r` to finitely many `n`, and the case `r = 4` for sufficiently large `n`;
  - Theorem 16 on a block in a small subgroup and pairs;
  - Theorem 1 when `n ≤ 16(r − 1)`;
  - the exhaustive Lean-checked results for `r = 2, n ≤ 63` and `r = 3, n ≤ 43`;
  - Theorems 7 and 8 for the sets that truth-mines leaves open;
  - the whole case `r = 2, n = 77`.

Details are in the section [Relation to other work](#relation-to-other-work).

## Background

An **even cycle decomposition** (ecd) of a graph partitions its edge set into cycles of even length. The cycles are coloured so that two cycles sharing a vertex receive different colours. If this is possible with `k` colours, the graph **admits a k-ecd**. The least such `k` is the **ecd index**.

The circulant `C_n(j_1, …, j_t)` has vertex set `ℤ/n`, and `v` is adjacent to `v ± j_i`. For a circulant of odd order `n` and degree `4r`, every ecd needs at least `2r + 1` colours. With `2r` colours, each colour class would be a union of even cycles through all vertices, which is impossible on an odd number of vertices.

**Conjecture 5 (Diko–Mazák).** For every `r ≥ 1`, every connected simple `4r`-regular circulant of odd order has ecd index `2r + 1`, with the exception of `K_5`, which has no ecd.

Diko and Mazák prove the conjecture in the following cases:

- many 4-regular circulants (their Theorem 19 treats `C_n(a, b)` with `a`, `b` invertible mod `n` and `b a⁻¹`, `a b⁻¹` of equal parity);
- `C_n(1, 2)` and `C_n(1, 3)` (Theorem 20);
- `C_n(1, 2, 3, 4)` (Theorem 22);
- `K_{4n+1}` (Theorem 23);
- circulants whose jumps pair up into suitable 4-regular factors, provided `n > 36(r − 1)` (Corollary 24).

## Results

All statements below are proved in Lean and use only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

**Theorem 1** (`EcdCirculants.ecdIndexEq_of_hom`). Let `n` be odd and let `J` be a set of `2r ≥ 2` jumps with `0 < j < n/2`. If `2r + 1` divides `n` and there is a `u` coprime to `2r + 1` such that every jump is congruent to `u` or `−u` modulo `2r + 1`, then `C_n(J)` has ecd index `2r + 1`.

**Corollary** (`EcdCirculants.ecdIndexEq_four_regular_of_three_dvd`, the case `r = 1`). If `n` is odd, `3 | n`, `0 < a < b < n/2` and `3 ∤ a`, `3 ∤ b`, then `C_n(a, b)` has ecd index 3.

**Theorem 2** (`EcdCirculants.ecdIndexEq_three_mul`). For every odd `m ≥ 3`, the circulant `C_{3m}(1, m)` has ecd index 3.

Theorem 1, the Corollary and Theorem 2 also hold for disconnected circulants.

**Theorem 3** (`EcdCirculants.ecdIndexEq_of_t19_pairs`, v0.4.0, 2 December 2026). Suppose the `2r` jumps of `C_n(J)` (`n` odd) split into `r` pairs `{a, b}` of units modulo `n`, that in each pair `b a⁻¹` and `a b⁻¹` (as residues in `[1, n − 1]`) have the same parity, and that `n > 16(r − 1)`. Then `C_n(J)` has ecd index `2r + 1`.

- The proof formalizes three ingredients:
  - Theorem 19 of Diko–Mazák with its third class a single 4-cycle (`t19Colouring`);
  - rotation merging, Lemma 21 of the paper (`ecdIndexEq_merge`);
  - a pigeonhole lemma choosing disjoint translates (`exists_disjoint_translates`).
- When it was published, Diko–Mazák's Corollary 24 needed `n > 36(r − 1)` and tomato414941's theorem needed `n > 64(r − 1)`. So Theorem 3 gave new cases for `16(r − 1) < n ≤ 36(r − 1)`.
- Later, truth-mines #25 (10 December) proved the same bound for all pairs of units, and more generally for pairs generating connected factors.
- Example: `ecd(C_37(1, 2, 3, 4, 5, 6)) = 7` (`EcdCirculants.ecdIndexEq_C37_1_to_6`, pairs `(1,3)`, `(2,6)`, `(4,5)`).

**Theorem 4** (`EcdCirculants.ecdIndexEq_of_unit_pairs`, 14 December 2026). If the `2r` jumps of `C_n(J)` (`n` odd, `n ≥ 7`) split into `r` pairs of units modulo `n` and `n > 16(r − 1)`, then the ecd index is `2r + 1`.

- This is Theorem 3 without the parity condition.
- For a pair where `c = b a⁻¹` is even and `t = c⁻¹` is odd, the colouring of Theorem 19 is changed so that it passes straight through two vertices. After scaling to `a = 1`, the third class is still the 4-cycle `{0, 1, 1 + c, c}`.
- The two straight vertices and the paths joining them are given in five cases: `c = 2`, `4 ≤ c < n/2`, and `c > n/2` with `t > n/2`, `n/3 < t < n/2` or `t < n/3`.
- A pair of the opposite parity reduces to this case by swapping its two jumps (`PairColouring.swap`).
- Theorem 4 is contained in truth-mines #25 (10 December, theorem `circulant_4r_invertible_16_ecdIndex`). We published it on 14 December without knowing #25. We keep it as an independent proof with a different construction.
- Example: `ecd(C_47(1, 2, 3, 4, 5, 9)) = 7` (`EcdCirculants.ecdIndexEq_C47_1_2_3_4_5_9`). None of the 15 pairings of these six jumps satisfies the parity condition of Theorem 3. This example is also contained in truth-mines #25.

**Theorem 5** (`EcdCirculants.ecdIndexEq_of_unit_or_third_pairs`, 15 December 2026). Let `n ≥ 15` be odd with `n > 16(r − 1)`. If the `2r` jumps split into `r` pairs, each of which is one of the following, then `C_n(J)` has ecd index `2r + 1`:

- a pair of units modulo `n`;
- a pair `(a, n/3)` with `gcd(a, n/3) = 1`, with `n ≥ 39` when `3 | a`.

The proof gives, by explicit tables, 3-ecds of `C_{3d}(1, d)` (`sqColouring`, `d ≥ 5` odd) and of `C_{3d}(3, d)` (`c3Colouring`, `d ≥ 13` odd, `3 ∤ d`) whose third class is a single 4-cycle. Other pairs `(a, n/3)` are reduced to these two by multiplication by a unit (`PairColouring.scale`, `PairColouring.negFst`).

Example: `ecd(C_69(1, 2, 4, 23)) = 5` (`EcdCirculants.ecdIndexEq_C69_1_2_4_23`).

A pair `(a, n/3)` with `gcd(a, n/3) = 1` generates a connected factor. truth-mines #25 gives a colouring with third class supported on 4 vertices for every connected 4-regular circulant of odd order. So Theorem 5 and this example are contained in #25.

**Theorem 6** (`EcdCirculants.ecdIndexEq_of_unit_third_twisted_pairs`, 17 December 2026). Let `n ≥ 15` be odd with `n > 64(r − 1)`. If the `2r` jumps split into `r` pairs, each as in Theorem 5 or a pair `(a, b)` with the following properties, then `C_n(J)` has ecd index `2r + 1`:

- `a` is a unit;
- `n = dL` with `d ≥ 3` and `L ≥ 5` odd;
- `b ≡ a d w (mod n)` with `0 < w ≤ L` coprime to `L`.

For the latter pairs we use a Lean port of vexpaer's Case 2a colouring (support 8, `exists_pairColouring_twisted`). Every pair in Theorem 6 generates a connected factor. So Theorem 6 and its example `ecd(C_75(1, 2, 5, 25)) = 5` (`EcdCirculants.ecdIndexEq_C75_1_2_5_25`) are contained in truth-mines #25, with the weaker bound `n > 16(r − 1)`.

**Disconnected pairs** (`EcdCirculants.ecdIndexEq_two_of_lift`, 17 December 2026). Let `n = g m`. If the following hold, then `C_n(a, b, g a', g b')` has ecd index 5:

- the pair `(a, b)` has a local 3-colouring with class 2 in `S₀`;
- `C_m(a', b')` has one with class 2 in `S₁`;
- every residue class mod `g` meets `S₀` in fewer than `m / |S₁|` points.

The proof translates the `g` copies of `C_m(a', b')` separately so that their class 2 avoids `S₀`.

Example: `ecd(C_65(1, 5, 10, 15)) = 5` (`EcdCirculants.ecdIndexEq_C65_1_5_10_15`):

- with the pair `(1, 5)` taken with `d = 5`, class 2 has at most 3 points in each residue class mod 5;
- `(10, 15) = 5 · (2, 3)`, and `3 · 4 < 13`.

Every pairing of these jumps contains a disconnected pair, and only one jump has additive order greater than 32. Our search of 20 December found no result containing this example, including truth-mines #25 and #235.

**Theorem 7** (`EcdCirculants.ecdIndexEq_of_pair_and_disconnected_units`, 17 December 2026, `r = 2`). Let `n = g m` be odd with `m ≥ 7`. Suppose the jumps are a pair `(a, b)` and a pair `(g a', g b')` with `a'`, `b'` units modulo `m`. If one of the following holds, then `C_n(J)` has ecd index 5:

- `(a, b)` is a pair as in Theorem 5 and `m > 16`;
- `(a, b)` is a pair of the latter type in Theorem 6 and `m > 32`.

Example: `ecd(C_99(1, 3, 6, 9)) = 5` (`EcdCirculants.ecdIndexEq_C99_1_3_6_9`). This example is also contained in truth-mines #235, since three of its jumps have additive order greater than 32.

**Theorem 8** (`EcdCirculants.ecdIndexEq_of_twisted_and_disconnected_units`, 17 December 2026, `r = 2`). Let `n = d L` with `d ≥ 3` and `L ≥ 13` odd. If the jumps are a pair `(a, b)` of the latter type in Theorem 6 (`b ≡ a d w`) and a pair `(d a', d b')` with `a'`, `b'` units modulo `L`, then `C_n(J)` has ecd index 5.

This colouring, also after multiplication by `a`, has at most 3 vertices of class 2 in each residue class mod `d` (`ttColouring_mul_col_card`), and `3 · 4 < L`.

Example: `ecd(C_69(1, 3, 6, 9)) = 5` (`EcdCirculants.ecdIndexEq_C69_1_3_6_9`). This example is also contained in truth-mines #235, since all its jumps have additive order greater than 16.

**Sets closed by Theorems 7 and 8.** For `r = 2` and `65 ≤ n ≤ 105`, we counted the connected jump sets that truth-mines #25 and #235 leave open, and how many of them Theorems 7 and 8 close. The count uses `computations/conjS/liftcount.py` with the truth-mines conditions added.

| `n` | left by truth-mines | closed by Theorems 7 and 8 |
|---|---|---|
| 65 | 520 | 480 |
| 69 | 165 | 165 |
| 75 | 4,100 | 200 |
| 77 | 365 | 0 |
| 81 | 5,454 | 972 |
| 85 | 112 | 0 |
| 87 | 364 | 364 |
| 91 | 822 | 720 |
| 93 | 455 | 455 |
| 95 | 168 | 0 |
| 99 | 1,290 | 0 |
| 105 | 7,291 | 636 |

**Copy-by-copy form** (`ecdIndexEq_two_of_lift_exact`). In each copy, it suffices that some translate of the class 2 of `C_m(a', b')` misses the class 2 of the first pair. With this form we proved the following examples, checking each copy with `decide`:

- `ecd(C_77(1, 7, 14, 21)) = 5` (`EcdCirculants.ecdIndexEq_C77_1_7_14_21`), with `d = 7`, `L = 11`, where `3 · 4 < 11` fails;
- `ecd(C_75(1, 3, 6, 15)) = 5` (`EcdCirculants.ecdIndexEq_C75_1_3_6_15`), with `d = 15`, `L = 5` and three copies of `C_25(1, 2)`;
- `ecd(C_105(1, 3, 15, 30)) = 5` (`EcdCirculants.ecdIndexEq_C105_1_3_15_30`), with `d = 3`, `L = 35` and fifteen copies of `C_7(1, 2)`. This example is also contained in truth-mines #235.

We found no result containing the first two examples, including truth-mines. How far this form reaches was counted in Python (`computations/conjS/liftexact.py`). Each jump set needs its own `decide` check, so in Lean we proved the examples above one by one.

**Theorem 9** (`EcdCirculants.exists_squareColouring`, 23 December 2026). Let `k ≥ 7` be odd and let `C_k(a, b)` be a connected 4-regular circulant. Then there is a local 3-colouring whose class 2 is the 4-cycle `(0, a, a + b, b)`.

- In the form "the support has 4 vertices" this was proved earlier by truth-mines #25 (10 December). The proof of Theorem 9 is independent of it.
- Theorem 9 proves Conjecture S (section below) in its original form.

**Theorem 10** (`EcdCirculants.ecdIndexEq_eight_regular`, 23 December 2026, `r = 2`). Every connected 8-regular circulant `C_n(J)` of odd order has ecd index 5.

- If the four jumps split into two pairs that generate subgroups of order greater than 16, the 4-cycles of Theorem 9 are placed so that they do not meet (`ecdIndexEq_of_large_pairs`).
- Otherwise, if `n ≥ 65`, three jumps generate a subgroup of order 7, 9, 11, 13 or 15. In this case we use colourings with 5 colours given by 70 tables (`ecdIndexEq_of_columnTable`).
- For `n ≤ 63`, neither of the two applies to 994 sets, with `n = 9, 11, 13, 15, 21, 27, 33, 39, 45`. We checked 104 representatives under multiplication by units with certificates. That all sets are covered is also checked by the Lean kernel (`allCovered`).
- For connected graphs, Theorem 10 contains Theorems 7 and 8, the result for `n = 77` and the results of v0.5.0 for `n ≤ 63`.

**Theorem 11** (24 December 2026, general `r`). Let the jumps of `C_n(J)` (`n` odd) be the disjoint union of `p` blocks. Suppose that the `i`-th block generates a subgroup of order `m_i`, and has on that subgroup a local colouring with "as many classes as the block has jumps" and "a last class on at most 4 vertices". If every `m_i` is greater than `16(p − 1)`, and all but one are greater than `32(p − 2)`, then the ecd index is `|J| + 1` (`EcdCirculants.ecdIndexEq_of_block_orders`).

- The condition depends on the number `p` of blocks and not on `r`. The blocks may have any size.
- If every block is a pair (two jumps), the colourings always exist by Theorem 9. Then `p = r` (`EcdCirculants.ecdIndexEq_of_pair_orders`). For `r = 3` the condition is that every pair generates a subgroup of order greater than 32.
- The case of pairs is mostly contained in the theorem `circulant_4r_paired_blocks_ecdIndex` of truth-mines #235. #235 covers the case where the orders of all pairs are greater than `32(r − 1)`, and the case where the indices of the pairs have a common multiple `G` that divides `n` and satisfies `16(r − 1)G < n`. What Theorem 11 extends is the constant in that condition.
- On 25 December 2026 we also proved a form with sums of indices in place of lower bounds on the orders (`EcdCirculants.ecdIndexEq_of_block_indices`, and `EcdCirculants.ecdIndexEq_of_pair_indices` for pairs). Let `g_i = n / m_i` be the index of block `i = 0, …, q`, and let `g_q` be the largest. If `16q < m_q`, and `16 Σ_{j<i} (g_i + g_j) ≤ n` for `i < q`, then the ecd index is `|J| + 1`.
  - This form applies to `n = 315` and four pairs of orders 315, 105, 63, 63. This case satisfies neither the condition on the orders in Theorem 11 nor the condition of #235.
- Example: let `q` be odd and `n = 17q`. If `a`, `b` are different from `q, 2q, 3q, 4q` and generate a subgroup of order greater than 16, then `C_n(q, 2q, 3q, 4q, a, b)` has ecd index 7 (`EcdCirculants.ecdIndexEq_of_seventeen`). In every splitting of these six jumps, some pair lies in the subgroup of order 17, so the conditions that use only pairs do not apply.

**Theorem 12** (24 December 2026, general `r`). Let `n = q m` be odd with `q > 1` and `m ≥ 9`. Suppose that `C_m(L)` has a local colouring with `|L|` classes and a last class on at most 4 vertices. For the other two jumps `a`, `b` put `h = gcd(n, a, b)`. Suppose that `h` is coprime to `q`. If `q > 3(h − 1)`, or if `q > 2h` and one of `a`, `b` is coprime to `q`, then `C_n(qL ∪ {a, b})` has ecd index `|L| + 3` (`EcdCirculants.ecdIndexEq_of_block_and_index_pair`).

- In particular, if `a` and `b` generate everything (`h = 1`), `q > 1` is enough (`EcdCirculants.ecdIndexEq_of_block_and_connected_pair`).
- The version of 24 December had the condition `q > 16(h − 1)`. On 25 December we weakened it by choosing the base points of the 4-cycles so that their differences modulo `q` are neither `0` nor `± a` (`exists_thin_shifts`, `exists_sparse_shifts`).
- The 4-cycles of the pair have at most two vertices in every coset of the subgroup of order `m`. Hence, if `2 · 4 < m`, the 4-cycle of the block can be placed coset by coset. For `h = 1`, the bound "at most two vertices" also appears in the proof of chronoai-shining for `r = 2` mentioned above.
- Example: `ecd(C_65(1, 2, 5, 10, 15, 20)) = 7` (`EcdCirculants.ecdIndexEq_C65_1_2_5_10_15_20`).

**Theorem 13** (`EcdCirculants.ecdIndexEq_twelve_regular_large`, 24 December 2026, improved on 25 December, `r = 3`). Let `n > 465` be odd and different from 945. Every connected 12-regular circulant of order `n` has ecd index 7.

- The version of 24 December had the condition `n > 3360`. The weaker condition in Theorem 12 extends the range.
- Classifying the orders of the six jumps shows that for these `n` one of the following holds. The orders reduce to finitely many combinations, which are checked by the kernel (`sextCheck`).
  - The jumps split into three pairs that generate subgroups of order greater than 32. In this case we use Theorem 11.
  - Four jumps generate a subgroup of order at most 31. In this case we use Theorems 11 and 12.
- For the latter, we give a colouring whose last class is a single 4-cycle for every connected 8-regular circulant of odd order `9 ≤ m ≤ 31` (`exists_quadColouring_le`).
  - For `m ≤ 15` we use 56 tables. For `17 ≤ m ≤ 31` we give tables for 391 representatives under multiplication by units. The tables were found by CP-SAT.
  - Both the correctness of the tables and that they cover all sets are checked by the Lean kernel.

**Theorem 14** (`EcdCirculants.ecdIndexEq_twelve_regular`, 25 December 2026, `r = 3`). Every connected 12-regular circulant of odd order has ecd index 7. That is, Conjecture 5 holds for `r = 3`.

- The orders outside the range of Theorem 13, `17 ≤ n ≤ 465` and `n = 945`, are reduced to a finite computation, all of which is checked by the Lean kernel.
  - We split the six jumps into three pairs and place the 4-cycles of the pairs one after another, each at the first position that is free. We place the 4-cycles of the first two pairs and keep the number of their vertices in every coset of the subgroup of the last pair at most `(m − 1)/4`, where `m` is the order of that subgroup. Then the 4-cycles of the last pair can be placed as well (`packOK`, `ecdIndexEq_of_pack`).
  - This method fails only for 18 combinations of orders with `n = 45, 75, 105, 165, 195, 231, 273, 315, 429`. For these we place the 4-cycles of all three pairs directly (`pack3OK`, `ecdIndexEq_of_pack3`).
  - For every `n` there are finitely many combinations of the orders of the six jumps. We multiply by a unit so that one jump becomes a divisor of `n`, and go through all choices of jumps with the given orders.
  - That no combination of orders and no choice of jumps is missing is also checked by the kernel (`orderCheck`, `ecdIndexEq_of_orderCheck`).
- For `n = 13, 15` we use four certificates of v0.6.0.
- The proof relies neither on the results of truth-mines nor on the coverage check in Python of v0.6.0.

**Theorem 15** (27 December 2026, general `r`). For a circulant `C_n(J)` of odd order, consider the following property (`AvoidsTwo n J` in Lean).

> For any two vertices `x`, `y` there is a local colouring with `|J|` classes and a last class that passes through neither `x` nor `y`.

If this property holds, the ecd index is `|J| + 1`. Let `r ≥ 1`, and suppose that for all `s ≥ 1` with `s < r`, every connected circulant with `2s` jumps and odd order different from 5 has this property. Then every connected circulant with `2r` jumps whose odd order `n` is at least `orderBound r`, a number that depends only on `r`, has the property as well (`EcdCirculants.avoidsTwo_of_orderBound_le`).

- Hence, for every `r`, Conjecture 5 for this `r` follows once the property is verified for finitely many circulants (`EcdCirculants.strongFor_of_small_orders`).
- However, `orderBound r` is large: `2^35` for `r = 2`, about `1.4×10^23` for `r = 3`, and `9·2^147` (about `1.6×10^45`) for `r = 4`. The finitely many remaining cases cannot be checked by computer as they stand.
- The cases `s = 1`, `s = 2` and `s = 3` are proved for all odd orders except 5 (`EcdCirculants.strongFor_one`, `EcdCirculants.strongFor_two`, `EcdCirculants.strongFor_three`). Hence Conjecture 5 for `r = 4` holds for all odd `n ≥ 9·2^147` (`EcdCirculants.ecdIndexEq_sixteen_regular_large`, 28 December 2026). For smaller `n`, the case `r = 4` is open except for some of the sets.
  - The proof for `s = 2` distinguishes the orders of the jumps as in Theorem 10. If the last class lies on fewer than `n/2` vertices, a translation makes it avoid two given vertices.
  - If three jumps lie in a subgroup of order 7 to 15, we use the case `s = 1` for two of them, and place the 4-cycle of the other two such that every coset contains at most two of its vertices (`EcdCirculants.avoidsTwo_of_sparse`).
  - For `n ≤ 31` we use the tables of Theorem 13. For almost all sets with `n = 33, 39, 45` and some sets with `n = 75`, the kernel checks a computation that places the 4-cycles of two pairs one after another (`QuadCheck.lean`).
  - The proof for `s = 3` splits the range of `n` into three parts.
    - For `n ≤ 23` we give tables for 100 representatives, with a last class on fewer than `n/2` vertices (`EcdCirculants.avoidsTwo_twelve_small`).
    - For `n > 465` except 945 we use the case distinction of Theorem 13 (`EcdCirculants.avoidsTwo_twelve_large`).
    - For `25 ≤ n ≤ 465` and `n = 945`, as in Theorem 14, the kernel checks a computation that places 4-cycles one after another (`EcdCirculants.avoidsTwo_of_strongCheck`). We add the condition that the last class lies on fewer than `n/2` vertices. For 45 combinations of orders with `n = 45, 55, 63, 75, 99, 105, 117, 165, 195, 225, 231, 273, 315, 429, 441`, the 4-cycles of all three pairs are placed directly. The kernel then checks that for every difference `d`, one of the given placements leaves two vertices with difference `d` that the last class misses.
- Order 5 is excluded because `K_5` has no even cycle decomposition.
- The proof goes as follows.
  - List the orders of the jumps from the largest to the smallest. If `n` is large enough, there is a place where the orders drop sharply. Each jump before this place is paired with a jump of small order.
  - Let `m` be the order of the subgroup generated by the jumps that are left. We place the 4-cycles of the pairs such that every coset of the subgroup of order `m` contains at most two of their vertices.
  - For the jumps that are left we use, in every coset, a colouring whose last class avoids these two vertices.
  - Let `n = q m`. Modulo `q`, the 4-cycles of the pairs fall into groups of four intervals of equal length. If we place the groups with long intervals first, there is enough room as soon as the orders of the pairs are at least `32 p m`, where `p` is the number of pairs (`EcdCirculants.exists_thin_positions`).
- The transfer step can also be used on its own (`EcdCirculants.avoidsTwo_of_large_pairs_over`). Let `n = q m`, and let `C_m(L)` have the property above (`L` may be empty). If each of the other `p` pairs generates a subgroup of order at least `32 p m`, then `C_n(qL ∪ pairs)` has the property as well.
- We also prove a form that only assumes that `C_m(L)` has an even cycle decomposition with `|L| + 1` classes (`EcdCirculants.ecdIndexEq_of_large_pairs_over`). This form also assumes, for every pair `a`, `b`, that none of `a`, `b`, `a + b`, `a − b` lies in the subgroup of order `m`.

**Theorem 16** (`EcdCirculants.avoidsTwo_of_fitOK`, 28 December 2026, general `r`). Let `r ≥ 1`, and suppose that for all `s ≥ 1` with `s < r`, every connected circulant with `2s` jumps and odd order different from 5 has the property of Theorem 15. Let `n` be odd, and split the `2r` jumps of `C_n(J)` into `p ≥ 1` pairs and the other `2(r − p)` jumps. Let `m ≠ 5` be the order of the subgroup generated by the other jumps, and `q = n/m`. Let pair `i` generate a subgroup of order `K_i ≥ 7`, and put

> `h_i = n/K_i`, `g_i = gcd(h_i, q)`, `c_i = h_i/g_i`.

If `16(Σ_{j<i} c_j(g_i + g_j − 1) + (c_i − 1)(2g_i − 1)) < q` for all `i`, and `8 Σ h_i < q`, then `C_n(J)` has the property of Theorem 15. Hence its ecd index is `2r + 1`.

- The condition only depends on the orders of the jumps. The case `p = r` (`m = 1`, `q = n`) is close to Theorem 11 for pairs.
- For `r = 4` the property is known for `s = 1, 2, 3` (Theorem 15), so that the condition can be applied directly.
- For a given order `n`, we also give a computation that goes through all combinations of the orders of `2r` jumps and checks that each of them has a splitting that satisfies the condition, with a proof that it is correct (`EcdCirculants.avoidsTwo_of_sweepOK`).

**The whole case `r = 2`, `n = 77`** (19 December 2026, now contained in Theorem 10).

- The known results (including truth-mines #25 and #235) leave 365 connected sets. Under multiplication by units they fall into 14 classes.
- A representative of each class is proved in Lean:
  - `C_77(1, 7, 14, 21)` by the copy-by-copy form;
  - the other 13 classes by direct certificates (`Instances/Cert77Example.lean`, `Instances/Cert77Classes.lean`). The certificates were found by CP-SAT, with the colourings of the two pairs free and only the requirement that their class-2 vertex sets be disjoint (`computations/conjS/certs77.py`).
- That every set lies in one of the 14 classes is checked in Python (`computations/conjS/cover77.py`), in the same way as for the certificates of v0.5.0.

So Conjecture 5 holds for connected circulants with `n = 77`, `r = 2`. For the other sets it relies on the known results listed above; of vexpaer's results, only Case 2a has been ported to Lean. The certificates are individual proofs for `n = 77`.

### Relation to other work

- **Diko–Mazák** prove Conjecture 5 for many 4-regular circulants (Theorems 19, 20), for `C_n(1, 2, 3, 4)` and `K_{4n+1}`, and for `4r`-regular circulants whose jumps pair up into suitable 4-regular factors when `n > 36(r − 1)` (Corollary 24).
- **tomato414941** proved the whole `r = 1` case in Lean (circulant-even-cycle-decompositions, 1 December). Our Corollary and Theorem 2 are contained in it. Later, in tomato414941/truth-mines, they proved the following in Lean with the standard axioms:
  - pull request #25 (10 December) shows two things:
    - every connected 4-regular circulant of odd order `n ≥ 7` has a 3-ecd whose third class is supported on exactly 4 vertices, which settles our Conjecture S below in the form "support 4";
    - if the jumps pair up into pairs generating connected factors, Conjecture 5 holds for `n ≥ 7` and `n > 16(r − 1)`;
  - pull request #235 (12 December) shows that Conjecture 5 holds if every jump has additive order greater than `16(r − 1)`, or at least `r` jumps have additive order greater than `32(r − 1)`, including disconnected cases;
  - these contain our Theorems 4, 5 and 6 and extend Theorem 3 (2 December). We checked the statements by reading their source (`Questions.lean`, `LargeStepOrders.lean`).
- **Theorem 1 for `r ≥ 2`**, when published (1 December), gave new cases such as `C_25(1, 4, 6, 9)` and `C_35(1, 4, 6, 14)`. These are now also contained in truth-mines #235. For `n ≤ 16(r − 1)` none of the results above applies, and Theorem 1 still gives new cases there.
- **vexpaer/justsomepaper** (`papers/diko-mazak-circulant-ecd`, Ximing Wang, 2 December, Lean, AI-assisted) proves Conjecture 5 for `n > 64(r − 1)` when each pair `(p1 < p2)` has `gcd(n, p1, p2) = 1` and is either a pair of units or satisfies `gcd(n, p2) ≥ 3` and `n / gcd(n, p2) ≥ 5`. For pairs not coprime to `n` it gives a construction with support 8 (a twisted torus). We found it on 15 December.
- **chronoai-shining** ([issue #2 of the lean4human repository for Conjecture 5](https://github.com/lean4human/L4H-20261211-101748-3AA1-OddOrderCirculantEvenCycleDecompositionIndex/issues/2), 21 December, AI-assisted) proves the whole of Conjecture 5 for `r = 2` in writing.
  - It starts from order 65 and extends the argument to all odd orders on the same day. For `n ≥ 77` it places the 4-cycles of two pairs coset by coset so that they do not meet. This approach is shared with the first half of the proof of Theorem 10.
  - The last case is treated differently. When three jumps lie in a small subgroup, Theorem 10 uses column tables with 5 colours, while chronoai-shining places the 4-cycles split into two vertices each.
  - It uses truth-mines #25 for the colourings of the 4-regular factors and the certificates of this repository for `n ≤ 63`. The lemmas on the case distinction and the placement are checked in Lean, and the assembly of the colouring is in writing.
  - As of 25 December it contains no results for `r ≥ 3`.
- **the-omega-institute/trureturing, issue #39947** (ElonSG, 4 December) is a report by an automated research agent. It states the following. Note that the report has not been reviewed by experts.
  - A paper proof of the `r = 1` case via 3-edge-colourings of an associated cubic graph.
  - An upper bound of `3r` colours in general, and the exact value `2r + 1` for Cartesian products of odd order.
  - Python certificate replays for all 11,506 connected circulants of degree at least 8 and order at most 35, and for 392 connected 4-regular circulants of order at most 73, in the latter with a canonical 4-cycle as one class.

  Our results for `r = 2` (`n ≤ 63`) and `r = 3` (`n ≤ 43`) overlap with their range `n ≤ 35`; ours are checked in Lean. https://github.com/the-omega-institute/trureturing/issues/39947
- **lean4human** registered Conjecture 5 of Diko–Mazák (11 December) and their Question 2 as open problems for Lean proofs. The repository for Conjecture 5 has the issue #2 of chronoai-shining mentioned above. As of 25 December we found no proof for general `r`.
- **The SAT check mentioned in the proof sketch of Theorem 2**: we checked that `C_21(1,7)`, `C_27(1,9)`, `C_33(1,11)`, `C_39(1,13)` and `C_45(1,15)` have no 3-ecd with the following properties:
  - one colour class consists of 4-cycles `(x, x+a, x+a+b, x+b)`;
  - the other two classes alternate between the two jumps at every vertex.

## Proofs in brief

**Lower bound** (`EcdCirculants.le_of_hasKEcd`). In a `2d`-regular graph every cycle through `v` uses two of the `2d` edges at `v`. So `v` lies on exactly `d` cycles of any ecd, all of different colours. With only `d` colours, every colour class is a union of even cycles through all vertices, so the order is even.

**From local colourings to ecds** (`EcdCirculants.LocalColouring.hasKEcd`). Give each edge a class in `{1, …, k}` and a bit, so that at every vertex the following hold (Proposition 2 of Diko–Mazák):

- each class is met by zero or by exactly two edges;
- when there are two, their bits differ.

Then each class spans a graph of maximum degree 2, whose components are cycles. The bit alternates along each cycle, so the edges with bit 1 form a perfect matching of the cycle, which therefore has even length.

**Theorem 1.** Let `φ(v) = u⁻¹ v mod (2r + 1)`. This is well defined because `2r + 1 | n`, and `φ(j) = ±1` for every jump.

- Number the jumps `j_0 < … < j_{2r−1}` and pair `j_{2p}` with `j_{2p+1}`.
- Give the edge `{v, v + j_i}` the class `φ(v) + 2⌊i/2⌋ + [φ(j_i) = 1]` and the bit `i mod 2`.
- At a vertex `v`, the forward and backward edges of `j_i` then lie in the classes `φ(v) + 2⌊i/2⌋` and `φ(v) + 2⌊i/2⌋ + 1`, one each.
- So the two jumps of pair `p` put exactly one edge of each bit into each of these two classes. The class `φ(v) + 2r` is unused at `v`.

**Theorem 2.** Write the vertices of `C_{3m}(1, m)` as `x + m t` with `0 ≤ x < m`, `t ∈ {0, 1, 2}`.

- The `m`-jumps form triangles `{x, x + m, x + 2m}`.
- The 1-jumps join column `x` to column `x + 1`; column `m − 1` is joined to column `0` one level up.
- A colour `c ∈ {0, …, 5}` stands for class `⌊c/2⌋` and bit `c mod 2`.

The forward edges at `x + m t` get the colours

| column type | `x` | 1-jump, `t = 0, 1, 2` | `m`-jump, `t = 0, 1, 2` |
|---|---|---|---|
| 0 | `0` | 1, 5, 3 | 0, 4, 5 |
| 1 | odd, `1 ≤ x ≤ m − 4` | 0, 3, 4 | 4, 2, 5 |
| 2 | even, `2 ≤ x ≤ m − 3` | 1, 5, 3 | 4, 2, 5 |
| 5 | `m − 2` | 2, 4, 1 | 3, 2, 0 |
| 6 | `m − 1` | 1, 2, 4 | 3, 5, 0 |

The local condition at a vertex depends only on the types of its column and of the previous column and on `t`. There are seven possible pairs of types, and each of the 21 cases is checked by `decide`.

The table comes from a SAT-solver colouring of `C_21(1, 7)` that has period two in its middle columns, so that the middle columns can be repeated. This makes the strip-insertion method of Diko–Mazák's Theorem 20 explicit.

## Formal verification

| | |
|---|---|
| Lean | `leanprover/lean4:v4.33.1` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` (tag `v4.33.1`) |
| Build | `lake exe cache get && lake build` |
| Axioms | `lake env lean scripts_axioms.lean`: `propext`, `Classical.choice`, `Quot.sound` only |
| CI | GitHub Actions (`.github/workflows/lean.yml`): build and axiom audit on every push |

The ecd index is formalized as in the paper (`EcdCirculants/Defs.lean`).

- A `k`-ecd is a finite family of closed walks together with a colouring by `Fin k`:
  - each walk is a cycle (`SimpleGraph.Walk.IsCycle`) of even length, and every edge lies on exactly one walk;
  - cycles of the same colour share no vertex.
- `EcdIndexEq G k` states that `G` admits a `k`-ecd and that every `k'`-ecd has `k ≤ k'`.
- Circulants are Mathlib's `SimpleGraph.circulantGraph` on `ZMod n`.

| File | Content |
|---|---|
| `Defs.lean` | k-ecds and the ecd index |
| `Local.lean` | local colouring ⇒ k-ecd (Proposition 2, one direction) |
| `LowerBound.lean` | parity lower bound for odd-order regular graphs |
| `Circulant.lean` | colouring circulants by forward edges; framework theorem |
| `Homomorphism.lean` | Theorem 1 |
| `Triangles.lean` | Theorem 2 |
| `Main.lean` | the corollary for `r = 1` |
| `Cert.lean` | kernel-checkable certificates for individual circulants |
| `Instances/` | certified instances |
| `Iso.lean` | isomorphism invariance; unit multiplication of circulants |
| `Merge.lean` | rotation merging; disjoint translates |
| `Theorem19.lean` | Theorem 19 of Diko–Mazák as a single-square pair colouring; Theorem 3 |
| `Straight.lean` | pair colourings passing straight through vertices: general construction from local conditions |
| `StraightCases.lean`, `StraightA.lean`, `StraightC.lean` | the five cases of Theorem 4 (generated) |
| `StraightHyps.lean` | lemmas excluding cases from `s t ≡ 1 (mod n)` and parity |
| `StraightMain.lean` | case split, parity swap, Theorem 4 |
| `PairMap.lean` | transport of pair colourings; multiplication by a unit; sign change |
| `ThreeSquare.lean` | `C_{3d}(1, d)` with a single 4-cycle as third class |
| `ThreeSquareB.lean`, `ThreeSquareBColour.lean` | `C_{3d}(3, d)` with a single 4-cycle as third class (generated table) |
| `ThreePair.lean`, `ThreePairB.lean` | pairs `(a, n/3)` reduced to the two cases above |
| `ThreeMain.lean` | Theorem 5 |
| `Lift.lean` | translation of pair colourings; a disconnected pair as `g` copies, each translated separately (`exists_lift_avoid`) |
| `TwistedTorus.lean` | port of vexpaer's Case 2a colouring (twisted torus, X. Wang) to `C_{dL}(1, d w)`: local condition (`ttColouring`) |
| `TwistedTorusSupport.lean` | its class 2 lies on at most 8 vertices (`ttColouring_support_card`) |
| `TwistedPair.lean` | pairs `(a, b)` with `a` a unit, by multiplication by `a` |
| `TwistedMain.lean` | Theorem 6 |
| `LiftMain.lean` | one pair and one disconnected pair (`ecdIndexEq_two_of_lift`); Theorem 7 |
| `TwistedColumn.lean` | class 2 of the twisted torus: at most 3 vertices per residue class mod `d`, also after multiplication by a unit |
| `LiftTwisted.lean` | Theorem 8 |
| `Blocks.lean`, `BlockShifts.lean`, `BlockMain.lean` | merging blocks of any size, placement by counting, Theorem 11 |
| `VertexShifts.lean`, `BlockMainB.lean` | placement by translations by arbitrary vertices, the form of Theorem 11 with sums of indices |
| `BlockExample.lean` | one block and one pair; the infinite family with a subgroup of order 17 |
| `BlockSmall.lean`, `BlockPair.lean` | Theorem 12 |
| `BlockRows.lean`, `BlockQuad.lean` | tables for the orders 9, 11, 13, 15 and their check |
| `BlockTransport.lean`, `BlockCert.lean`, `BlockCover.lean`, `QuadMain.lean` | tables for the orders 17 to 31, transfer by multiplication by units, and the check that all sets are covered |
| `SextOrders.lean`, `SextCases.lean` | classification of the orders of six jumps |
| `TwelvePairs.lean`, `TwelveQuad.lean`, `LargeTwelve.lean` | Theorem 13 |
| `Pack.lean`, `PackThree.lean` | the procedure that places 4-cycles one after another, and the proof that it is correct |
| `TwelveRules.lean`, `TwelveCover.lean`, `Instances/Pack*.lean` | checks for each combination of orders, and the check that all sets are covered |
| `TwelveRegular.lean` | Theorem 14 |
| `EcdToLocal.lean` | from an even cycle decomposition to a local colouring (the converse of `Local.lean`) |
| `ThinPairs.lean`, `Reduction.lean` | placement of the 4-cycles of pairs such that they meet disjoint sets of cosets, and the reduction to a small subgroup |
| `AvoidTwo.lean`, `LargeOrder.lean`, `StrongOne.lean` | Theorem 15 and its case `s = 1` |
| `PairsColouring.lean`, `QuadCheck.lean`, `StrongTwo.lean`, `StrongTwoMain.lean` | the case `s = 2` of Theorem 15 |
| `DoubledPair.lean`, `StrongThreeLarge.lean` | the case `s = 3`, `n > 465` of Theorem 15 |
| `StrongThreeRules.lean`, `StrongThreeCover.lean`, `Instances/Strong*.lean` | the case `s = 3`, `25 ≤ n ≤ 465` and `n = 945` of Theorem 15 |
| `StrongThree.lean` | summary of the case `s = 3` of Theorem 15, and `r = 4` for sufficiently large `n` |
| `OrderRule.lean` | Theorem 16 |
| `OrderCover.lean` | the check of all combinations of orders |
| `SparsePack.lean`, `SparseCover.lean` | the same check with one more rule, which places the 4-cycles of the pairs one after another |
| `SixCover.lean`, `StrongThreeSmall.lean`, `Instances/Six13.lean` to `Six23.lean` | the case `s = 3`, `n ≤ 23` of Theorem 15 (100 tables, and the check that they cover all sets) |

## Computational evidence for the 4-regular case

`computations/` contains the Python scripts (OR-Tools CP-SAT) used during the research. They provide computational evidence; the proofs are in the Lean files.

- `ecd3.py` is a SAT model of Proposition 2 (k-ecd colourings). For `7 ≤ n ≤ 31`, every connected 4-regular circulant of odd order outside Theorems 19 and 20 of Diko–Mazák has a 3-ecd (`census_uncovered_n7_31.txt`, 206 graphs).
- `parity.py` and `residual.py` treat the connected 4-regular circulants `C_n(a, b)` of odd order with `33 ≤ n ≤ 99`. Each of them falls under one of the following (`coverage_n33_99.txt`):
  - Theorem 19 of Diko–Mazák (6590 graphs);
  - Theorem 1 (1659);
  - Theorem 2 (87);
  - the 4-cycle construction described below (9787);
  - a 3-ecd found by the SAT model (78, all of the form `C_{3m}(3c, m)`).
- `verify.py`, `strip.py` and `base7.json` are independent numerical checks of the colourings of Theorems 1 and 2, and the computation of the base colouring of `C_21(1, 7)`.

So every connected 4-regular circulant of odd order `n` with `7 ≤ n ≤ 99` has ecd index 3. This part is computational evidence.

## Certificates for individual circulants

`EcdCirculants/Cert.lean` turns a colouring found by a SAT solver into a Lean proof.

- A certificate gives, for each jump, the colour (`0 … 2|J|+1`) of every forward edge, packed four bits per vertex into one natural number.
- `checkAll` checks the local condition of Proposition 2 with natural-number bit operations only. So `decide +kernel` checks it in about a second even for `n = 63`.
- `ecdIndexEq_of_check` proves that a successful check gives ecd index `|J| + 1`.

Example: `EcdCirculants.ecdIndexEq_C63_1_2_4_8` (`ecd(C_63(1, 2, 4, 8)) = 5`).

## All 8-regular circulants of odd order at most 63 (v0.5.0)

`EcdCirculants/Instances/R2/` contains 10,309 Lean theorems `EcdCirculants.R2.c<n>_<a>_<b>_<c>_<d>`.

- There is one theorem for each isomorphism class (under multiplication by units) of connected 8-regular circulants `C_n(a, b, c, d)` with `n` odd and `9 ≤ n ≤ 63`.
- Each states `ecd(C_n(a, b, c, d)) = 5` and is proved by a kernel-checked certificate, using `decide +kernel`.

The related files are as follows.

- `computations/certs/r2_n9_63.jsonl` contains the certificates, found with CP-SAT.
- `computations/coverage_r2.py` re-checks every certificate independently of Lean, and checks that every connected 4-set of jumps with `n ≤ 63` is a unit multiple of a certified one. Its output is `computations/certs/r2_coverage_check.txt` (0 failures, 0 uncovered sets).
- Transport along unit multiplication is proved in Lean (`circulantIsoMul`, `ecdIndexEq_of_iso`). That no set is missed is checked in Python.

So **Conjecture 5 holds for `r = 2` and all odd `n ≤ 63`**.

Generation, Lean files, batched build and coverage are driven by the scripts `computations/watchdog.ps1`, `computations/pipeline_build.sh` and `computations/build_r2.sh`, which give the same result when run again. Building in batches avoids running out of memory.

## All 12-regular circulants of odd order at most 43 (v0.6.0)

`EcdCirculants/Instances/R3/` contains 10,699 Lean theorems `EcdCirculants.R3.c<n>_<j1>_..._<j6>`.

- There is one theorem for each isomorphism class (under multiplication by units) of connected 12-regular circulants `C_n(j_1, …, j_6)` with `n` odd and `13 ≤ n ≤ 43`.
- Each states `ecd(C_n(j_1, …, j_6)) = 7` and is proved by a kernel-checked certificate, using `decide +kernel`.

The related files are as follows.

- `computations/certs/r3_n13_43.jsonl` contains the certificates, found with CP-SAT.
- `computations/coverage.py 3 43 computations/certs/r3_n13_43.jsonl` re-checks them independently and checks coverage. Its output is `computations/certs/r3_coverage_check.txt` (0 failures, 0 uncovered sets). As for `r = 2`, that no set is missed is checked in Python.

So **Conjecture 5 holds for `r = 3` and all odd `n ≤ 43`**. This range is now contained in Theorem 14. The truth-mines results apply for `n > 32`. Our search up to 20 December found no other Lean result for `n ≤ 32`.

The whole procedure is run by `computations/watchdog_r.ps1 -R 3 -NMAX 43`, in the following order:

1. generate certificates with `gencerts.py`;
2. write the Lean files with `mklean.py 3 …`;
3. build in batches with `pipeline_build_r.sh 3`;
4. check coverage with `coverage.py`.

## Independent check of related work

On 2 December 2026 we rebuilt tomato414941/circulant-even-cycle-decompositions at commit `16e001d` with Lean 4.35.0 (`lake build Challenge Solution`). The build succeeded, and `circulantFour_odd_complete_classification`, `circulant_four_r_invertible_large_ecdIndex`, `circulant_four_r_prime_large_ecdIndex` and `circulant_odd_four_r_ecdIndex_ge` depend only on `propext`, `Classical.choice` and `Quot.sound`.

## A single 4-cycle suffices as the third class (Conjecture S, proved by truth-mines #25)

On 2 December (v0.3.0) we stated the following conjecture.

**Conjecture S.** Every connected 4-regular circulant `C_n(a, b)` of odd order `n ≥ 7` has a 3-ecd whose third class is the single 4-cycle `(0, a, a + b, b)`.

truth-mines #25 (10 December) proved that every connected 4-regular circulant of odd order at least 7 has a 3-ecd whose third class is supported on exactly 4 vertices. A class supported on 4 vertices is a single 4-cycle. The form that includes the 4-cycle `(0, a, a + b, b)` is proved in Theorem 9.

The computational evidence at the time the conjecture was stated was as follows.

- `minsupp_all.py` checked every connected `C_n(a, b)` with `7 ≤ n ≤ 41` (up to multiplier isomorphism) by minimising the support of the third class with CP-SAT (`single_square_third_class_n7_41.txt`).
- `minnonalt.py` treats the case where `a`, `b` are invertible and Theorem 19 of Diko–Mazák does not apply. In the computed examples, two vertices where the other two classes do not alternate were enough (`min_nonalternating.txt`). For `C_{3m}(1, m)` this number grows with `m`.
- ElonSG (trureturing issue #39947) independently report 392 connected 4-regular circulants of order at most 73 with a colouring that has a canonical 4-cycle as one class.

Together with Diko–Mazák's rotation merging (Lemma 21), this gives Conjecture 5 when the jumps split into pairs `{a, b}` with `gcd(a, b, n) = 1` and `n > 16(r − 1)`. truth-mines #25 proves it in this form.

## Degree 8 (`r = 2`)

By Theorem 10, Conjecture 5 holds for `r = 2`. The text of the proof is in [`docs/r2/README.md`](docs/r2/README.md), and the scripts that check the tables in the text are in [`computations/squares/`](computations/squares/). Note that it has not been peer reviewed by experts.

## Open cases

The `r = 1` case is settled by tomato414941, `r = 2` by Theorem 10 and `r = 3` by Theorem 14. For `r ≥ 4` Conjecture 5 is open, except for the following cases:

- the cases covered by the results of Diko–Mazák, tomato414941 (including truth-mines #25 and #235) and vexpaer;
- the cases covered by Theorem 1, Theorems 3 to 6 and Theorems 11, 12 and 15 above.

By truth-mines #235, every open case with `r ≥ 4` has a jump of additive order at most `16(r − 1)`.

## Progress log

Since v0.6.0 the work has been recorded day by day in [`docs/progress/`](docs/progress/) (in Japanese), including the plans, dead ends, corrections, and the time and usage spent. The scripts used there are in `computations/conjS/`, `computations/general/`, `computations/squares/` and `computations/general_r/`.

## Literature search

We searched for earlier and parallel work on 1, 5, 15, 20, 23, 24, 25 and 27 December 2026.

- The search covered arXiv, the web, GitHub (repositories, code, issues and pull requests), `google-deepmind/formal-conjectures`, the Left to Solve problem board and lean4human.
- It found the following:
  - 2 December: tomato414941's `r = 1` result (published the same day);
  - 5 December: trureturing issue #39947;
  - 15 December: vexpaer/justsomepaper;
  - 20 December: pull requests #25 and #235 of tomato414941/truth-mines, the lean4human registrations, and further trureturing issues.
  - 24 December: the written proof for `r = 2` by chronoai-shining (published 21 December).
- For the search of 23 December we stated that no other result on the remaining `r = 2` cases was found. That search looked only at the main lean4human repository and missed the issue in the separate repository for Conjecture 5.
- The searches of 24 and 25 December found no result for `r ≥ 3` that contains Theorem 13 or 14.
- Checks before 20 December looked only at the updates of tomato414941/circulant-even-cycle-decompositions and missed the truth-mines pull requests.
- Note that the full texts of some related papers (such as those on `H`-colourings of 4-regular graphs by Malnegro, Ozeki and others, and a PhD thesis of Molinari) could not be obtained.

The search does not guarantee completeness. Please open an issue if a result here is already known.

## How this was produced

**Who did what**

- The repository owner (gamishi) chose the problem, set the scope and the schedule, and approved each publication and release.
- An AI system (Claude, by Anthropic) produced the mathematics, the computations, the Lean code and the text, and carried out the literature searches.

**What has been checked**

- Every theorem in the section "Results" is checked by the Lean kernel. For the results of v0.5.0 and v0.6.0 and the result for `n = 77`, that the representatives exhaust all sets was checked in Python. Theorems 10, 13 and 14 do not rely on this check. Note that the work has not been reviewed by experts.
- The faithfulness of the formal definitions to the paper is discussed in the section "Formal verification". Please report any discrepancy.

## References

- A. Diko and J. Mazák, *Even cycle decompositions of small regular graphs*, arXiv:2611.41240, and the references therein.

## License

Apache License 2.0 (see `LICENSE`).
