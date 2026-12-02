# Changelog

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
