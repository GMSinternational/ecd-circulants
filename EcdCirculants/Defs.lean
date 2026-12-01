import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Even cycle decompositions and the ecd index

We follow A. Diko and J. Mazák, *Even cycle decompositions of small regular graphs*
(arXiv:2611.41240).  An *even cycle decomposition* (ecd) of a graph partitions its edges
into even cycles.  Colouring the cycles so that cycles sharing a vertex receive different
colours, a graph *admits a `k`-ecd* if this can be done with `k` colours (some colours may be
unused).  The *ecd index* is the least such `k`.
-/

namespace EcdCirculants

open SimpleGraph

variable {V : Type*}

/-- A `k`-ecd of `G`: finitely many cycles of `G`, all of even length, such that every edge of
`G` lies on exactly one of them, together with a colouring of the cycles by `k` colours in which
cycles of the same colour are vertex-disjoint. -/
structure KEcd (G : SimpleGraph V) (k : ℕ) where
  /-- The number of cycles. -/
  m : ℕ
  /-- A base vertex of each cycle. -/
  base : Fin m → V
  /-- The cycles, as closed walks. -/
  cyc : ∀ i, G.Walk (base i) (base i)
  isCycle : ∀ i, (cyc i).IsCycle
  even : ∀ i, Even (cyc i).length
  /-- Every edge lies on exactly one cycle. -/
  partition : ∀ e ∈ G.edgeSet, ∃! i, e ∈ (cyc i).edges
  /-- The colour of each cycle. -/
  colour : Fin m → Fin k
  /-- Distinct cycles of the same colour share no vertex. -/
  proper : ∀ i j, i ≠ j → colour i = colour j → ∀ v ∈ (cyc i).support, v ∉ (cyc j).support

/-- `G` admits a `k`-ecd. -/
def HasKEcd (G : SimpleGraph V) (k : ℕ) : Prop := Nonempty (KEcd G k)

/-- The ecd index of `G` is `k`: `G` admits a `k`-ecd, and every `k'`-ecd of `G` has `k ≤ k'`. -/
def EcdIndexEq (G : SimpleGraph V) (k : ℕ) : Prop :=
  HasKEcd G k ∧ ∀ k', HasKEcd G k' → k ≤ k'

end EcdCirculants
