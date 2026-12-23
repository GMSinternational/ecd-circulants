# Changelog

## [Unreleased]

### Fixed
- DOI in the README and `CITATION.cff`: `10.5281/zenodo.24753742` belongs to v0.5.1. The DOI that always points to the latest
  version is `10.5281/zenodo.24753741`.

### Added
- DOI of version 0.8.0 (`10.5281/zenodo.25559231`).

## [0.8.0] - 2026-12-23

### Added
- **Theorem 10** (`ecdIndexEq_eight_regular`, `EightRegular.lean`, `Instances/SmallEight.lean`): every connected 8-regular
  circulant of odd order has ecd index 5, that is, Conjecture 5 for `r = 2`. The coverage of the small orders is checked
  by the kernel (`Instances/SmallCheck.lean`), not only in Python.
- **Theorem 9** (`exists_squareColouring`, `SingleSquare.lean`, `SquarePair.lean`): Conjecture S in its original form, with a
  proof independent of truth-mines #25.
- `Columns.lean`, `Instances/ColumnTables.lean`: colourings with five classes that repeat along columns.
- `docs/r2/`: the text of the proof for `r = 2` and all odd `n >= 9` (Japanese source and English translation), with
  tables and checks in `computations/squares/`. (The first versions of the same day used truth-mines #25 and #235 and
  much larger tables.)
- `EcdCirculants/Quotient.lean`: `PairColouring.pullback` and `ecdIndexEq_two_of_quotient`, the first step of the Lean
  version of that proof (pull two pair colourings back from `ZMod d` to `ZMod n`, `d ∣ n`, and merge them).
- `EcdCirculants/Placement.lean`: `ecdIndexEq_two_of_placement`, Lemma 2 of `docs/r2/` with the colourings of the
  components as assumptions; the application `ecdIndexEq_of_mod_75` and the example `ecdIndexEq_C75_1_5_10_25`.
- `EcdCirculants/Counting.lean`: `ecdIndexEq_two_of_card`, the counting argument of Lemma 3 of `docs/r2/` in the same form.
- `computations/general/`: scripts that reduce the 942 shapes to 161 small bases, a partial table search with a
  separate checker, and a layer construction for the special values of `n` (numerical work in progress, not a proof).

### Fixed
- Progress log: the count of 20 December missed sets at special `n` whose column shape is not in the list of 942.

## [0.7.0] - 2026-12-20

### Added
- Theorems 4 to 8, the disconnected-pair lift (`ecdIndexEq_two_of_lift`, `ecdIndexEq_two_of_lift_exact`),
  the examples listed in the README, and the whole case `r = 2, n = 77` (details in the dated entries below).
- `README.ja.md`, a Japanese README. The Japanese version is the source and `README.md` is its translation.
- Japanese text in the docstrings of the main theorems (Theorems 1 to 8, the Corollary and the two lift theorems).
- Abstract in `CITATION.cff` (English and Japanese); `version` and `date-released`.
- Progress log in `docs/progress/` and scripts in `computations/conjS/`.

### Changed
- Author in `CITATION.cff` and `.zenodo.json` changed from an organization name to a person (gamishi).
- README rewritten as a translation of the Japanese version; sentences listing what was not done were
  replaced by what was done and found.

### Fixed
- Novelty claims in the README. Pull requests #25 (10 December 2026) and #235 (12 December 2026) of
  tomato414941/truth-mines contain our Theorems 4, 5 and 6 and several examples, which we had
  published from 14 to 17 December without knowing them. We found them on 20 December 2026, because
  our earlier checks looked only at tomato414941/circulant-even-cycle-decompositions. The README now
  states which results are contained in theirs, that Theorem 3 and Conjecture S (2 December) came
  first, and the counts of sets still open after their results.

### Dated entries
- 2026-12-19: examples `ecd(C_75(1, 3, 6, 15)) = 5` and `ecd(C_105(1, 3, 15, 30)) = 5` by
  `ecdIndexEq_two_of_lift_exact` (`Instances/LiftExactExample.lean`; twisted torus with `d` not equal
  to the gcd of the disconnected pair). Python count of the exact form
  (`computations/conjS/liftexact.py`), reported in the README as a count only. Generator scripts
  `genA.py`, `genC.py` now reproduce `StraightA.lean`, `StraightC.lean` exactly (no unused `rw`).
- 2026-12-19: certificate `ecd(C_77(1, 11, 22, 33)) = 5` (`Instances/Cert77Example.lean`), a set
  the two-pair lift does not reach; found by CP-SAT (`computations/conjS/twopair_cert.py`). A single
  instance only.
- 2026-12-19: certificates for 12 more isomorphism classes at `n = 77`
  (`Instances/Cert77Classes.lean`); with `C_77(1, 7, 14, 21)` and `C_77(1, 11, 22, 33)`, every
  class left at `n = 77` after the known results and Theorems 5, 6 has a proved representative
  (coverage in `computations/conjS/cover77.py`).
- 2026-12-17: `ecdIndexEq_two_of_lift_exact` (exact avoidance per copy instead of counting).
  Example `ecd(C_77(1, 7, 14, 21)) = 5`.
- 2026-12-17: Theorem 8 (`ecdIndexEq_of_twisted_and_disconnected_units`, `r = 2`, `LiftTwisted.lean`):
  a twisted-torus pair with `d` equal to the gcd of a disconnected pair `d (a', b')` of units mod
  `L ≥ 13`; per-column bound `ttColouring_mul_col_card` (`TwistedColumn.lean`). Example
  `ecd(C_69(1, 3, 6, 9)) = 5`.
- 2026-12-17: `LiftMain.lean`: `ecdIndexEq_two_of_lift` (one pair and one disconnected pair, copies
  translated separately). First disconnected example `ecd(C_65(1, 5, 10, 15)) = 5`.
- 2026-12-17: Theorem 7 (`ecdIndexEq_of_pair_and_disconnected_units`, `r = 2`): a pair as in
  Theorem 5 (`m > 16`) or a twisted-torus pair (`m > 32`) with a disconnected pair `g (a', b')` of
  units mod `m`. Example `ecd(C_99(1, 3, 6, 9)) = 5`.
- 2026-12-17: Theorem 6 (`ecdIndexEq_of_unit_third_twisted_pairs`, `TwistedPair.lean`,
  `TwistedMain.lean`): twisted-torus pairs `(a, b)` with `a` a unit (support 8, by multiplication by
  `a`) allowed besides the pairs of Theorem 5, for `n > 64(r − 1)`. Pairs of units and twisted-torus
  pairs alone were already covered by vexpaer; new is the mix with pairs `(unit, n/3)`.
  New example `ecd(C_75(1, 2, 5, 25)) = 5`. The per-pair step of Theorem 5 is now the lemma
  `exists_pairColouring_unit_or_third`.
- 2026-12-16: `Lift.lean`: translation of pair colourings, and pair colourings of a disconnected
  pair `(g a, g b)` from `g` separately translated copies of a colouring of `C_m(a, b)`
  (`exists_lift_avoid`). Groundwork only; no new ecd result yet.
- 2026-12-16: `TwistedTorus.lean`: vexpaer's Case 2a colouring of the twisted torus (X. Wang),
  restated by column and row types and pulled back to `C_{dL}(1, d w)`; local condition proved
  (`ttColouring`), and its class 2 lies on at most 8 vertices (`ttColouring_support_card`,
  `TwistedTorusSupport.lean`). Not yet used in a theorem: no new ecd result yet.
- 2026-12-15: Theorem 5 (`ecdIndexEq_of_unit_or_third_pairs`): pairs `(a, n/3)` with
  `gcd(a, n/3) = 1` allowed besides pairs of units; single-square 3-ecds of `C_{3d}(1, d)` and
  `C_{3d}(3, d)`; unit multiplication of pair colourings (`PairMap.lean`).
  New example `ecd(C_69(1, 2, 4, 23)) = 5`.
- 2026-12-15: cite vexpaer/justsomepaper (found today). Progress log in `docs/progress/`, scripts in
  `computations/conjS/`.
- 2026-12-14: Theorem 4 (`ecdIndexEq_of_unit_pairs`, commit 860f4cf): Theorem 3 without the parity
  condition. For `r = 2` this was already known; new for `r ≥ 3`, `16(r − 1) < n ≤ 64(r − 1)`.
  Example `ecd(C_47(1, 2, 3, 4, 5, 9)) = 7`.
- All new theorems: standard axioms only, no `sorry`, no `native_decide`.

## 2026-12-05 (v0.6.0)
- 10,699 certified 12-regular circulants: Conjecture 5 holds for `r = 3` and all odd `n <= 43`
  (one Lean theorem per isomorphism class; coverage and independent re-check in Python).
- Generic pipeline scripts for any `r`: `mklean.py R`, `coverage.py R NMAX`, `watchdog_r.ps1`,
  `pipeline_build_r.sh`.
- Related work: cite the-omega-institute/trureturing issue #39947 (4 December 2026).
- GitHub Actions CI (build and axiom audit) and badge.

## 2026-12-02 (v0.5.0)
- 10,309 certified 8-regular circulants: Conjecture 5 holds for `r = 2` and all odd `n <= 63`
  (one Lean theorem per isomorphism class; coverage and independent re-check in Python).
- Independent rebuild of tomato414941/circulant-even-cycle-decompositions (commit 16e001d):
  build succeeds, standard axioms only.
- Zenodo metadata (`.zenodo.json`); pipeline scripts.

## 2026-12-02 (v0.4.0)
- Theorem 3 (`ecdIndexEq_of_t19_pairs`): Theorem 19 pairs + rotation merging give Conjecture 5
  for `n > 16(r - 1)`; example `ecd(C_37(1,...,6)) = 7`.
- Formalized Theorem 19 of Diko–Mazák (`t19Colouring`) and a disjoint-translates lemma.
- `Iso.lean`: the ecd index is invariant under graph isomorphism; multiplication by a unit gives
  isomorphisms `C_n(J) ≅ C_n(K)` when `±uJ = ±K`.
- `Merge.lean`: rotation merging (Lemma 21 of Diko–Mazák) as a general Lean theorem
  (`ecdIndexEq_merge`).
- `Cert.lean`: one-shot wrapper `ecdIndexEq_of_certOK`; `Instances/R2`: certified 8-regular
  circulants (so far all isomorphism classes with `n ≤ 21`).
- Computations: no counterexample to Conjecture 5 for `r = 2`, `n ≤ 41` and `r = 3`, `n ≤ 33`
  (all isomorphism classes); explicit single-square 3-ecds of `C_{3m}(1, m)` for all odd
  `m ≥ 9` (checked numerically up to `m = 401`).

## 2026-12-02 (v0.3.0)
- Certificate checker `Cert.lean` with soundness theorem `ecdIndexEq_of_check`; example
  `ecd(C_63(1,2,4,8)) = 5`.
- Computational evidence for Conjecture S (a single 4-cycle suffices as third class) for
  `7 <= n <= 41`.

## 2026-12-02
- Added a status note and a "Relation to other work" section: the full `r = 1` case of
  Conjecture 5 had already been proved in Lean by tomato414941/circulant-even-cycle-decompositions
  (published about one hour earlier). Our `r = 1` results are special cases of theirs; the claim of
  novelty is restricted to Theorem 1 for `r ≥ 2` outside their scope. No change to the Lean code.

## 2026-12-01
- Initial release: Theorem 1, its `r = 1` corollary, Theorem 2, computational evidence for
  `n ≤ 99`.
