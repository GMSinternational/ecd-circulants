import EcdCirculants.SextOrders

/-! Kernel check of `sextCheck`. The files are separate so that they build in parallel. -/

namespace EcdCirculants

lemma sextE : ([13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] : List ℕ).all sextCheck = true := by
  decide +kernel

end EcdCirculants
