import EcdCirculants.BlockRows
import EcdCirculants.Instances.BlockTables

/-! Kernel check of tables in `BlockTables.lean`. The files are separate so that they build in parallel. -/

namespace EcdCirculants

lemma blockTables13_ok : ∀ e ∈ blockTables13, RowsOk 13 e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  decide +kernel

end EcdCirculants
