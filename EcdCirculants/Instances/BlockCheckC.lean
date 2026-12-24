import EcdCirculants.BlockRows
import EcdCirculants.Instances.BlockTables

/-! Kernel check of tables in `BlockTables.lean`. The files are separate so that they build in parallel. -/

namespace EcdCirculants

lemma blockTables15_ok₁ : ∀ e ∈ blockTables15.take 12, RowsOk 15 e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  decide +kernel

end EcdCirculants
