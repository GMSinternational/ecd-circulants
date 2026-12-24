import EcdCirculants.SextOrders

/-! Kernel check of `sextCheck`. The files are separate so that they build in parallel. -/

namespace EcdCirculants

lemma sextA : ([3] : List ℕ).all sextCheck = true := by
  decide +kernel

end EcdCirculants
