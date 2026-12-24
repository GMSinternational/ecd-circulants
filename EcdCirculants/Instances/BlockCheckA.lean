import EcdCirculants.BlockRows
import EcdCirculants.Instances.BlockTables

/-! Kernel check of tables in `BlockTables.lean`. The files are separate so that they build in parallel. -/

namespace EcdCirculants

lemma blockTables9_ok : ∀ e ∈ blockTables9, RowsOk 9 e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  decide +kernel

lemma blockTables11_ok : ∀ e ∈ blockTables11, RowsOk 11 e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  decide +kernel

end EcdCirculants
