# Even cycle decompositions of odd circulants

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24753742.svg)](https://doi.org/10.5281/zenodo.24753742)
[![Lean build](https://github.com/GMSinternational/ecd-circulants/actions/workflows/lean.yml/badge.svg)](https://github.com/GMSinternational/ecd-circulants/actions/workflows/lean.yml)

Lean 4 / Mathlib formalization of two infinite families of cases of **Conjecture 5** of

> A. Diko and J. Mazák, *Even cycle decompositions of small regular graphs*,
> [arXiv:2611.41240](https://arxiv.org/abs/2611.41240) (30 November 2026).

> **Status (updated 5 December 2026).** The full `r = 1` (4-regular) case of Conjecture 5 was
> proved in Lean, together with large-order results for `r ≥ 2`, by
> [tomato414941/circulant-even-cycle-decompositions](https://github.com/tomato414941/circulant-even-cycle-decompositions)
> (first published 1 December 2026, 15:47 UTC, about one hour before this repository; registered
> with the Palomar registry). We found that work only after publishing. Our Corollary and Theorem 2
> below are special cases of their `r = 1` theorem, so we claim no priority for them. Our possibly
> new contributions are Theorem 1 and Theorem 3 for `r ≥ 2` outside the scope of their theorems,
> and the Lean-checked exhaustive results for `r = 2`, `n ≤ 63` and `r = 3`, `n ≤ 43`; see
> [Relation to other work](#relation-to-other-work).

The results below are partial: they do **not** settle Conjecture 5 for `r ≥ 2`.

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

**Theorem 3** (`EcdCirculants.ecdIndexEq_of_t19_pairs`, added in v0.4.0). If the `2r` jumps of
`C_n(J)` (`n` odd) split into `r` pairs `{a, b}` of units modulo `n` such that `b a⁻¹` and `a b⁻¹`
(as residues in `[1, n − 1]`) have the same parity, and `n > 16(r − 1)`, then `C_n(J)` has ecd
index `2r + 1`. The proof formalizes Theorem 19 of Diko–Mazák with its third class a single 4-cycle
(`t19Colouring`), their rotation merging (Lemma 21, `ecdIndexEq_merge`) and a pigeonhole lemma for
disjoint translates (`exists_disjoint_translates`). Diko–Mazák's Corollary 24 needs
`n > 36(r − 1)` and tomato414941's theorem needs `n > 64(r − 1)`, so this gives new cases for
`16(r − 1) < n ≤ 36(r − 1)`; example: `ecd(C_37(1, 2, 3, 4, 5, 6)) = 7`
(`EcdCirculants.ecdIndexEq_C37_1_to_6`, pairs `(1,3)`, `(2,6)`, `(4,5)`).

**Theorem 4** (`EcdCirculants.ecdIndexEq_of_unit_pairs`, unreleased). If the `2r` jumps of
`C_n(J)` (`n` odd, `n ≥ 7`) split into `r` pairs `{a, b}` of units modulo `n` and `n > 16(r − 1)`,
then `C_n(J)` has ecd index `2r + 1`. This removes the parity condition of Theorem 3. For a pair
where `c = b a⁻¹` is even and `t = c⁻¹` is odd, the colouring of Theorem 19 is modified so that it
passes straight through two vertices; its third class is still the single 4-cycle
`{0, 1, 1 + c, c}` (after scaling `a = 1`). The two straight vertices and the paths joining them are
given in five cases (`c = 2`; `4 ≤ c < n/2`; `c > n/2` with `t > n/2`, `n/3 < t < n/2`, `t < n/3`);
the opposite parity reduces to this by swapping the pair (`PairColouring.swap`).
For `r = 2` this case was already covered (our certificates for `n ≤ 63`, tomato414941 for
`n > 64`); the new range is `r ≥ 3` with `16(r − 1) < n ≤ 64(r − 1)` and some pair of mixed parity.
Example: `ecd(C_47(1, 2, 3, 4, 5, 9)) = 7` (`EcdCirculants.ecdIndexEq_C47_1_2_3_4_5_9`); none of the
15 pairings of these jumps satisfies the parity condition of Theorem 3.

**Theorem 5** (`EcdCirculants.ecdIndexEq_of_unit_or_third_pairs`, unreleased). Let `n ≥ 15` be odd
and `n > 16(r − 1)`. If the `2r` jumps split into `r` pairs, each either a pair of units modulo `n`
or a pair `(a, n/3)` with `gcd(a, n/3) = 1` (and `n ≥ 39` when `3 | a`), then `C_n(J)` has ecd
index `2r + 1`. The new ingredient is a 3-ecd of `C_{3d}(1, d)` (`sqColouring`, `d ≥ 5` odd) and of
`C_{3d}(3, d)` (`c3Colouring`, `d ≥ 13` odd, `3 ∤ d`) whose third class is a single 4-cycle; other
pairs `(a, n/3)` are reduced to these by multiplication by a unit (`PairColouring.scale`,
`PairColouring.negFst`). Example: `ecd(C_69(1, 2, 4, 23)) = 5`
(`EcdCirculants.ecdIndexEq_C69_1_2_4_23`), which, as far as we know, none of the results listed
below covers: in each of the three pairings, `23 = 69/3` is paired with a unit, and such a pair
has `n / gcd(n, 23) = 3 < 5`, outside vexpaer's condition. For pairs `(3e, n/3)` vexpaer already has a
construction with support 8; what is new is support 4 for pairs `(unit, n/3)`.

**Theorem 6** (`EcdCirculants.ecdIndexEq_of_unit_third_twisted_pairs`, unreleased). Let `n ≥ 15` be
odd and `n > 64(r − 1)`. If the `2r` jumps split into `r` pairs, each as in Theorem 5 or a
twisted-torus pair `(a, b)` (`a` a unit, `n = dL` with `d ≥ 3` and `L ≥ 5` odd,
`b ≡ a d w (mod n)` with `0 < w ≤ L` coprime to `L`), then `C_n(J)` has ecd index `2r + 1`. The
twisted-torus pairs use our port of vexpaer's Case 2a colouring (support 8,
`exists_pairColouring_twisted`). Pairs of units and twisted-torus pairs together are already
covered by vexpaer's theorem (same bound `n > 64(r − 1)`); what is new is mixing them with pairs
`(unit, n/3)` of Theorem 5. Example: `ecd(C_75(1, 2, 5, 25)) = 5`
(`EcdCirculants.ecdIndexEq_C75_1_2_5_25`, pairs `(1, 25)` and `(2, 5)`); in each of the three
pairings some pair has quotient 3 or is disconnected, so, as far as we know, none of the results
listed below covers it. In our enumeration for `65 ≤ n ≤ 105`, this closes, beyond Theorem 5 and
the known results, the jump sets with a pair `(unit, n/3)` whose partner pair is connected with
`n / gcd ≥ 5` (e.g. 1,140 sets for `n = 75`, 4,212 for `n = 81`).

**Disconnected pairs** (`EcdCirculants.ecdIndexEq_two_of_lift`, unreleased). Let `n = g m`. If the
pair `(a, b)` has a local 3-colouring with class 2 in `S₀`, `C_m(a', b')` has one with class 2 in
`S₁`, and every residue class mod `g` meets `S₀` in fewer than `m / |S₁|` points, then
`C_n(a, b, g a', g b')` has ecd index 5: the `g` copies of `C_m(a', b')` are translated separately
so that their class 2 avoids `S₀`. Example: `ecd(C_65(1, 5, 10, 15)) = 5`
(`EcdCirculants.ecdIndexEq_C65_1_5_10_15`, pairs `(1, 5)` as a twisted torus with `d = 5`, at most 3
points of class 2 per residue class mod 5, and `(10, 15) = 5 · (2, 3)`, `3 · 4 < 13`). Every pairing
of these jumps contains a disconnected pair, so, as far as we know, no earlier result covers it.
**Theorem 7** (`EcdCirculants.ecdIndexEq_of_pair_and_disconnected_units`, unreleased, `r = 2`).
Let `n = g m` be odd, `m ≥ 7`. If the jumps are a pair `(a, b)` and a pair `(g a', g b')` with `a'`,
`b'` units mod `m`, where `(a, b)` is as in Theorem 5 and `m > 16`, or a twisted-torus pair and
`m > 32`, then `C_n(J)` has ecd index 5. Example: `ecd(C_99(1, 3, 6, 9)) = 5`
(`EcdCirculants.ecdIndexEq_C99_1_3_6_9`). In our enumeration, beyond the known results and
Theorems 5 and 6, Theorem 7 closes 165 jump sets for `n = 69`, 120 for `n = 75`, 972 for `n = 81`,
11,700 for `n = 99` and 13,120 for `n = 105`, none for `n = 65, 77, 85, 91, 95`.

**Theorem 8** (`EcdCirculants.ecdIndexEq_of_twisted_and_disconnected_units`, unreleased, `r = 2`).
Let `n = d L` with `d ≥ 3` odd and `L ≥ 13` odd. If the jumps are a twisted-torus pair `(a, b)`
(`a` a unit, `b ≡ a d w`) and a pair `(d a', d b')` with `a'`, `b'` units mod `L`, then `C_n(J)` has
ecd index 5. The twisted-torus colouring, multiplied by `a`, has at most 3 vertices of class 2 in
each residue class mod `d` (`ttColouring_mul_col_card`), and `3 · 4 < L`. Example:
`ecd(C_69(1, 3, 6, 9)) = 5` (`EcdCirculants.ecdIndexEq_C69_1_3_6_9`). In our enumeration,
Theorems 7 and 8 together close, of the jump sets left after the known results and Theorems 5 and
6: 480 of 520 for `n = 65`, all 3,795 for `n = 69`, 2,400 of 6,300 for `n = 75`, 3,240 of 7,722
for `n = 81`, 1,792 of 1,904 for `n = 85`, all for `n = 87` and `n = 93`, 720 of 822 for `n = 91`,
3,024 of 3,192 for `n = 95`, 11,700 of 20,010 for `n = 99`, 13,696 of 30,277 for `n = 105`, and
none of the 365 for `n = 77` (`computations/conjS/liftcount.py`).

Counting is not always needed: `ecdIndexEq_two_of_lift_exact` only asks that in each copy some
translate of the class 2 of `C_m(a', b')` misses the class 2 of the first pair. With this,
`ecd(C_77(1, 7, 14, 21)) = 5` (`EcdCirculants.ecdIndexEq_C77_1_7_14_21`, twisted torus `d = 7`,
`L = 11`, where `3 · 4 < 11` fails; checked copy by copy with `decide`). Two more examples where
the twisted torus has `d` different from the gcd `g` of the disconnected pair (so Theorem 8 does not
apply and `8 · 4 < m` fails): `ecd(C_75(1, 3, 6, 15)) = 5` (`d = 15`, `L = 5`; three copies of
`C_25(1, 2)`) and `ecd(C_105(1, 3, 15, 30)) = 5` (`d = 3`, `L = 35`; fifteen copies of `C_7(1, 2)`)
(`EcdCirculants.ecdIndexEq_C75_1_3_6_15`, `EcdCirculants.ecdIndexEq_C105_1_3_15_30`).

How far the exact form reaches is so far only a Python count, not a Lean theorem: each jump set
needs its own `decide` check. Checking the hypothesis of `ecdIndexEq_two_of_lift_exact` with a
twisted-torus or unit pair as the first pair and the 4-cycle of `C_m(a', b')` as the second
(`computations/conjS/liftexact.py`), the sets left after the known results and Theorems 5 and 6
that would be closed by this or by the counts above are: 300 of the 365 for `n = 77`, 4,440 of
6,300 for `n = 75`, 6,885 of 7,722 for `n = 81`, 15,000 of 20,010 for `n = 99`, 16,480 of 30,277
for `n = 105`; for the other `n` the numbers do not change. Only the examples above are proved.

### Relation to other work

* **Diko–Mazák** prove Conjecture 5 for many 4-regular circulants (Theorems 19, 20), for
  `C_n(1, 2, 3, 4)` and `K_{4n+1}`, and for `4r`-regular circulants whose jumps pair up into suitable
  4-regular factors when `n > 36(r − 1)` (Corollary 24).
* **tomato414941/circulant-even-cycle-decompositions** proves, in Lean, the whole `r = 1` case
  (every connected simple 4-regular circulant of odd order other than `K_5` has ecd index 3), and
  for `r ≥ 2` the cases where all `2r` jumps are coprime to `n` and `n > 64(r − 1)`, or `n` is prime
  with `n > 64(r − 1)`. Our Corollary and Theorem 2 are contained in their `r = 1` theorem.
* **Theorem 1 for `r ≥ 2`** gives, as far as we know, new cases where neither of the above applies:
  small orders such as `C_25(1, 4, 6, 9)` (`r = 2`, `n = 25 ≤ 36`, all jumps `≡ ±1 mod 5`), and
  jumps that are not coprime to `n` such as `C_35(1, 4, 6, 14)` (`r = 2`, `gcd(14, 35) = 7`).
* **vexpaer/justsomepaper, `papers/diko-mazak-circulant-ecd`** (Ximing Wang, 2 December 2026, Lean,
  AI-assisted; we found it only on 15 December 2026) proves Conjecture 5 for `n > 64(r − 1)` when
  each pair `(p1 < p2)` has `gcd(n, p1, p2) = 1` and is either a pair of units or satisfies
  `gcd(n, p2) ≥ 3` and `n / gcd(n, p2) ≥ 5`, with a support-8 construction ("twisted torus") for
  pairs that are not coprime to `n`. We have not rebuilt it ourselves.
* **the-omega-institute/trureturing, issue #39947** (ElonSG, 4 December 2026, an automated
  research agent, no human review) gives a paper proof of the `r = 1` case via 3-edge-colourings
  of an associated cubic graph, an upper bound of `3r` classes in general, the exact value
  `2r + 1` for odd-order Cartesian products, and reports Python certificate replays for all
  11,506 connected circulants of degree at least 8 and order at most 35, and for 392 connected
  4-regular circulants of order at most 73 with a canonical 4-cycle as one class. Our `r = 2`
  (`n ≤ 63`) and `r = 3` (`n ≤ 43`) results overlap with their range `n ≤ 35`; ours are checked in
  Lean. Their 4-regular data supports Conjecture S below beyond our range.
  See https://github.com/the-omega-institute/trureturing/issues/39947
* For the record, the SAT check mentioned in the Theorem 2 proof sketch: for `C_21(1,7)`,
  `C_27(1,9)`, `C_33(1,11)`, `C_39(1,13)`, `C_45(1,15)` there is no 3-ecd in which one colour class
  consists of 4-cycles `(x, x+a, x+a+b, x+b)` and the other two classes alternate between the two
  jumps at every vertex.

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
| CI | GitHub Actions (`.github/workflows/lean.yml`): build and axiom audit on every push |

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
| `Cert.lean` | kernel-checkable certificates for individual circulants |
| `Instances/` | certified instances |
| `Iso.lean` | isomorphism invariance; unit multiplication of circulants |
| `Merge.lean` | rotation merging; disjoint translates |
| `Theorem19.lean` | Theorem 19 of Diko–Mazák as a single-square pair colouring; Theorem 3 |
| `Straight.lean` | Straight-through pair colourings: general construction from local conditions |
| `StraightCases.lean`, `StraightA.lean`, `StraightC.lean` | The five cases of Theorem 4 (generated) |
| `StraightHyps.lean` | Exclusion lemmas from `s t ≡ 1 (mod n)` and parity |
| `StraightMain.lean` | Case split, parity swap, Theorem 4 |
| `PairMap.lean` | Transport of pair colourings; multiplication by a unit; sign change |
| `ThreeSquare.lean` | `C_{3d}(1, d)` with a single-square third class |
| `ThreeSquareB.lean`, `ThreeSquareBColour.lean` | `C_{3d}(3, d)` with a single-square third class (generated table) |
| `ThreePair.lean`, `ThreePairB.lean` | Pairs `(a, n/3)` reduced to the two cases above |
| `ThreeMain.lean` | Theorem 5 |
| `Lift.lean` | Translation of pair colourings; disconnected pairs as `g` copies, each copy translated separately (`exists_lift_avoid`); groundwork, no new ecd result yet |
| `TwistedTorus.lean` | Port of vexpaer's Case 2a colouring (twisted torus, X. Wang) to `C_{dL}(1, d w)`: local condition (`ttColouring`) |
| `TwistedTorusSupport.lean` | Its class 2 lies on at most 8 vertices (`ttColouring_support_card`) |
| `TwistedPair.lean` | Twisted-torus pairs `(a, b)` with `a` a unit, by multiplication by `a` |
| `TwistedMain.lean` | Theorem 6 |
| `LiftMain.lean` | One pair and one disconnected pair (`ecdIndexEq_two_of_lift`); Theorem 7 |
| `TwistedColumn.lean` | Class 2 of the twisted torus: at most 3 vertices per residue class mod `d`, also after multiplication by a unit |
| `LiftTwisted.lean` | Theorem 8 |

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

## Certificates for individual circulants

`EcdCirculants/Cert.lean` turns a colouring found by a SAT solver into a Lean proof. A certificate
gives, for each jump, the colour (`0 … 2|J|+1`) of every forward edge, packed four bits per vertex
into one natural number. `checkAll` verifies the local condition of Proposition 2 with natural-number
bit operations only, so `decide +kernel` checks it in about a second for `n = 63` (no
`native_decide`), and `ecdIndexEq_of_check` proves that a successful check gives ecd index
`|J| + 1`. Example: `EcdCirculants.ecdIndexEq_C63_1_2_4_8` (`ecd(C_63(1, 2, 4, 8)) = 5`).

## All 8-regular circulants of odd order at most 63 (v0.5.0)

`EcdCirculants/Instances/R2/` contains 10,309 Lean theorems `EcdCirculants.R2.c<n>_<a>_<b>_<c>_<d>`,
one for every isomorphism class (under multiplication by units) of connected 8-regular circulants
`C_n(a, b, c, d)` with `n` odd and `9 ≤ n ≤ 63`, each stating `ecd(C_n(a, b, c, d)) = 5` and proved
by a kernel-checked certificate (`decide +kernel`, no `native_decide`).

* `computations/certs/r2_n9_63.jsonl`: the certificates (found with CP-SAT).
* `computations/coverage_r2.py`: re-checks every certificate independently of Lean and checks that
  every connected 4-set of jumps with `n ≤ 63` is a unit multiple of a certified one; its output
  is `computations/certs/r2_coverage_check.txt` (0 failures, 0 uncovered sets). Transport along
  unit multiplication is proved in Lean (`circulantIsoMul`, `ecdIndexEq_of_iso`); the coverage
  itself is checked in Python, not in Lean.

Consequently **Conjecture 5 holds for `r = 2` and all odd `n ≤ 63`**. Together with the
theorem of tomato414941 for invertible jumps and `n > 64`, the remaining open `r = 2` cases are
`n ≥ 65` with a jump not coprime to `n` (minus the cases covered by Theorems 1 and 3).

The pipeline (generation, Lean files, batched build, coverage) is driven by the idempotent
scripts `computations/watchdog.ps1`, `computations/pipeline_build.sh` and
`computations/build_r2.sh`; building in batches avoids running out of memory.

## All 12-regular circulants of odd order at most 43 (v0.6.0)

`EcdCirculants/Instances/R3/` contains 10,699 Lean theorems `EcdCirculants.R3.c<n>_<j1>_..._<j6>`,
one for every isomorphism class (under multiplication by units) of connected 12-regular circulants
`C_n(j_1, …, j_6)` with `n` odd and `13 ≤ n ≤ 43`, each stating `ecd(C_n(j_1, …, j_6)) = 7` and
proved by a kernel-checked certificate (`decide +kernel`, no `native_decide`).

* `computations/certs/r3_n13_43.jsonl`: the certificates (found with CP-SAT).
* `computations/coverage.py 3 43 computations/certs/r3_n13_43.jsonl`: independent re-check and
  coverage, output `computations/certs/r3_coverage_check.txt` (0 failures, 0 uncovered sets). As
  for `r = 2`, the coverage step is checked in Python, not in Lean.

Consequently **Conjecture 5 holds for `r = 3` and all odd `n ≤ 43`**. The large-order theorems of
tomato414941 apply for `r = 3` only when `n > 128`, and Theorem 3 above only when `n > 32` and the
jumps pair up suitably, so most of these cases were not covered before.

The generic pipeline is `computations/watchdog_r.ps1 -R 3 -NMAX 43` (generation with
`gencerts.py`, Lean files with `mklean.py 3 …`, batched build with `pipeline_build_r.sh 3`,
then `coverage.py`).

## Independent check of related work

On 2 December 2026 we rebuilt tomato414941/circulant-even-cycle-decompositions at commit
`16e001d` with Lean 4.35.0 (`lake build Challenge Solution`). The build succeeded, and
`circulantFour_odd_complete_classification`, `circulant_four_r_invertible_large_ecdIndex`,
`circulant_four_r_prime_large_ecdIndex` and `circulant_odd_four_r_ecdIndex_ge` depend only on
`propext`, `Classical.choice` and `Quot.sound`.

## Work in progress: a single 4-cycle suffices

tomato414941 ask whether the third colour class of a 3-ecd of a 4-regular circulant can always be
supported on a bounded number of vertices, including non-invertible jumps. Our computations suggest
the strongest possible answer:

**Conjecture S.** Every connected 4-regular circulant `C_n(a, b)` of odd order `n ≥ 7` has a 3-ecd
whose third class is the single 4-cycle `(0, a, a + b, b)`.

* `minsupp_all.py`: verified for every connected `C_n(a, b)` with `7 ≤ n ≤ 41` (up to multiplier
  isomorphism) by minimising the support of the third class with CP-SAT
  (`single_square_third_class_n7_41.txt`).
* `minnonalt.py`: when `a, b` are invertible and Theorem 19 of Diko–Mazák does not apply, only two
  vertices need to break the alternation of the two other classes in the examples computed
  (`min_nonalternating.txt`); for `C_{3m}(1, m)` the number grows with `m`.

ElonSG (trureturing issue #39947, see above) independently report 392 connected 4-regular circulants
of order at most 73, each with a canonical 4-cycle as one class, which extends this evidence.

Conjecture S together with Diko–Mazák's rotation merging (Lemma 21) would give Conjecture 5 whenever
`n > 16(r − 1)` and the jumps can be paired into pairs `{a, b}` with `gcd(a, b, n) = 1`.

## What remains open

The `r = 1` case is settled by tomato414941 (see above). For `r ≥ 2`, Conjecture 5 remains open
for circulants of order `n ≤ 64(r − 1)` or with jumps not coprime to `n`, except for the cases
covered by Theorems 1, 3, 4, 5, 6, 7 and 8, Corollary 24 of Diko–Mazák and their other results, the results
of tomato414941 and vexpaer, and the exhaustive results for `r = 2`, `n ≤ 63` and `r = 3`,
`n ≤ 43` above. For `r = 2` and `n ≥ 65`, our enumeration for `65 ≤ n ≤ 105` (allowing the two
jumps of a pair to be swapped in vexpaer's condition) leaves two types: a pair containing `n/3`
whose partner pair is not a pair of units, and jump sets for which every pairing contains a
disconnected pair (e.g. `C_65(1, 5, 10, 15)`). Theorem 6 closes the first type when the partner
pair is connected with `n / gcd ≥ 5`, and Theorems 7 and 8 close many sets of the second type (see
the counts after Theorem 8). Still open for `65 ≤ n ≤ 105` in our enumeration (`n = 77` is now
closed, see below): sets where the disconnected pair is not a multiple of a pair of units, or the copies are too small for the bounds `3 · 4 < m`, `4 · 4 < m`,
`8 · 4 < m` used here.

**`n = 77` (2026-12-19).** The 365 sets for `n = 77` left after the known results and Theorems 5
and 6 fall into 14 classes under multiplication by units. Each class has a representative proved in
Lean: `C_77(1, 7, 14, 21)` by the exact lift, and 13 by direct certificates
(`Instances/Cert77Example.lean`, `Instances/Cert77Classes.lean`), found by CP-SAT with the
colourings of two pairs free and their class-2 vertex sets disjoint
(`computations/conjS/certs77.py`). That every set lies in one of the 14 classes is checked in
Python (`computations/conjS/cover77.py`), as for the certificates of v0.5.0. So for `n = 77`, `r = 2`
and connected circulants, Conjecture 5 holds, relying for the other sets on the known results listed
above (including vexpaer's, which is not formalized here except Case 2a). Certificates cover one
`n` at a time; they are not a general construction.

## Progress log

Work since v0.6.0 is recorded day by day, including the plans, dead ends, corrections and the time
and usage spent, in [`docs/progress/`](docs/progress/) (in Japanese). The scripts used there are in
`computations/conjS/`.

## Literature search

We searched arXiv, the web, GitHub code search, `google-deepmind/formal-conjectures` and the
Left to Solve problem board on 1 December 2026 (repeated on 5 December 2026, which found the
trureturing issue above, and on 15 December 2026, which found vexpaer/justsomepaper) for earlier work on ecds of circulants and found
none beyond Diko–Mazák; the work of tomato414941 appeared the same day and was found on
2 December 2026. Some related papers (e.g. on `H`-colourings of 4-regular graphs by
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
