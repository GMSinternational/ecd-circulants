import EcdCirculants.SextOrders

/-! Kernel check of `sextCheck`. The files are separate so that they build in parallel. -/

namespace EcdCirculants

lemma sextB : ([5] : List ℕ).all sextCheck = true := by
  decide +kernel

end EcdCirculants
