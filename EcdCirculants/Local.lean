import EcdCirculants.Defs

/-!
# From a local colouring to an even cycle decomposition

This is the "if" direction of Proposition 2 of Diko–Mazák: an assignment of a class in
`Fin k` and a bit to every edge, such that at every vertex each class is met by either no edge
or by exactly two edges carrying different bits, yields a `k`-ecd.
-/

namespace EcdCirculants

open SimpleGraph

variable {V : Type*}

set_option linter.unusedSectionVars false

/-- Local colouring data for a graph `G`: a class and a bit for every ordered adjacent pair,
symmetric along edges, such that at each vertex every class is met by zero or two edges, and
two edges of the same class at a vertex carry different bits. -/
structure LocalColouring (G : SimpleGraph V) (k : ℕ) where
  cls : V → V → Fin k
  bit : V → V → Bool
  cls_symm : ∀ v w, G.Adj v w → cls v w = cls w v
  bit_symm : ∀ v w, G.Adj v w → bit v w = bit w v
  partner : ∀ v w, G.Adj v w → ∃ w', G.Adj v w' ∧ w' ≠ w ∧ cls v w' = cls v w
  distinct : ∀ v w w', G.Adj v w → G.Adj v w' → w ≠ w' → cls v w = cls v w' →
    bit v w ≠ bit v w'

namespace LocalColouring

variable {G : SimpleGraph V} {k : ℕ} (L : LocalColouring G k)

/-- The spanning subgraph formed by the edges of class `c`. -/
def classGraph (c : Fin k) : SimpleGraph V where
  Adj v w := G.Adj v w ∧ L.cls v w = c
  symm := ⟨fun v w h => ⟨h.1.symm, (L.cls_symm v w h.1).symm.trans h.2⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

lemma classGraph_le (c : Fin k) : L.classGraph c ≤ G := fun _ _ h => h.1

lemma classGraph_isCycles (c : Fin k) : (L.classGraph c).IsCycles := by
  intro v hv
  obtain ⟨w, hw⟩ := hv
  have hw' : G.Adj v w ∧ L.cls v w = c := hw
  obtain ⟨w', hvw', hne, hcls⟩ := L.partner v w hw'.1
  rw [Set.ncard_eq_two]
  refine ⟨w, w', hne.symm, ?_⟩
  ext y
  simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hy
    have hy' : G.Adj v y ∧ L.cls v y = c := hy
    by_contra hcon
    push Not at hcon
    -- three distinct edges of class `c` at `v` would need pairwise distinct bits
    have h1 := L.distinct v w w' hw'.1 hvw' hne.symm (by rw [hcls])
    have h2 := L.distinct v w y hw'.1 hy'.1 (Ne.symm hcon.1) (by rw [hw'.2, hy'.2])
    have h3 := L.distinct v w' y hvw' hy'.1 (Ne.symm hcon.2) (by rw [hcls, hw'.2, hy'.2])
    revert h1 h2 h3
    cases L.bit v w <;> cases L.bit v w' <;> cases L.bit v y <;> simp
  · rintro (rfl | rfl)
    · exact hw
    · exact ⟨hvw', hcls.trans hw'.2⟩

/-- In a cycle, the set of vertices has as many elements as the cycle has edges. -/
lemma card_support_toFinset [DecidableEq V] {G : SimpleGraph V} {u : V} {p : G.Walk u u} (hp : p.IsCycle) :
    p.support.toFinset.card = p.length := by
  have hnil : ¬ p.Nil := hp.not_nil
  have hmem : u ∈ p.support.tail := Walk.end_mem_tail_support hnil
  have hsupp : p.support = u :: p.support.tail := by
    cases p with
    | nil => exact absurd Walk.Nil.nil hnil
    | cons h q => simp
  have h1 : p.support.toFinset = p.support.tail.toFinset := by
    rw [hsupp, List.toFinset_cons, Finset.insert_eq_of_mem (List.mem_toFinset.mpr hmem)]
    simp
  rw [h1, List.toFinset_card_of_nodup hp.support_nodup]
  have := p.length_support
  rw [hsupp] at this
  simpa using this

/-- A cycle in which, at every vertex, the two incident cycle edges carry different bits has
even length. -/
lemma even_length_of_alternating [Fintype V] [DecidableEq V] {H : SimpleGraph V} {u : V} {p : H.Walk u u}
    (hp : p.IsCycle) (bit : V → V → Bool) (hsymm : ∀ x y, H.Adj x y → bit x y = bit y x)
    (halt : ∀ x y y', p.toSubgraph.Adj x y → p.toSubgraph.Adj x y' → y ≠ y' →
      bit x y ≠ bit x y') :
    Even p.length := by
  classical
  let M : H.Subgraph :=
    { verts := p.toSubgraph.verts
      Adj := fun x y => p.toSubgraph.Adj x y ∧ bit x y = true
      adj_sub := fun h => p.toSubgraph.adj_sub h.1
      edge_vert := fun h => p.toSubgraph.edge_vert h.1
      symm := ⟨fun x y h => ⟨h.1.symm, (hsymm x y (p.toSubgraph.adj_sub h.1)).symm.trans h.2⟩⟩ }
  have hM : M.IsMatching := by
    intro x hx
    have hx' : x ∈ p.support := (Walk.mem_verts_toSubgraph p).mp hx
    have h2 := hp.ncard_neighborSet_toSubgraph_eq_two hx'
    obtain ⟨y, y', hyy', hset⟩ := Set.ncard_eq_two.mp h2
    have hy : p.toSubgraph.Adj x y := by
      have : y ∈ p.toSubgraph.neighborSet x := by rw [hset]; simp
      exact this
    have hy' : p.toSubgraph.Adj x y' := by
      have : y' ∈ p.toSubgraph.neighborSet x := by rw [hset]; simp
      exact this
    have hb := halt x y y' hy hy' hyy'
    have hnb : ∀ z, p.toSubgraph.Adj x z → z = y ∨ z = y' := by
      intro z hz
      have : z ∈ p.toSubgraph.neighborSet x := hz
      rw [hset] at this
      simpa using this
    by_cases hby : bit x y = true
    · refine ⟨y, ⟨hy, hby⟩, ?_⟩
      rintro z ⟨hz, hbz⟩
      rcases hnb z hz with rfl | rfl
      · rfl
      · exfalso; apply hb; rw [hby, hbz]
    · have hby' : bit x y' = true := by
        cases h1 : bit x y <;> cases h2 : bit x y' <;> simp_all
      refine ⟨y', ⟨hy', hby'⟩, ?_⟩
      rintro z ⟨hz, hbz⟩
      rcases hnb z hz with rfl | rfl
      · exact absurd hbz hby
      · rfl
  have hev := hM.even_card
  have hverts : M.verts.toFinset = p.support.toFinset := by
    ext x
    simp [M]
  rw [hverts, card_support_toFinset hp] at hev
  exact hev


section Construction

variable [Fintype V] [DecidableEq V]

/-- A cycle of the class graph through `x` contains every class edge at `x`. -/
lemma toSubgraph_adj_of_mem {c : Fin k} {u : V} {p : (L.classGraph c).Walk u u}
    (hp : p.IsCycle) {x y : V} (hx : x ∈ p.support) (hxy : (L.classGraph c).Adj x y) :
    p.toSubgraph.Adj x y := by
  have hsub : p.toSubgraph.neighborSet x ⊆ (L.classGraph c).neighborSet x :=
    p.toSubgraph.neighborSet_subset x
  have h1 := hp.ncard_neighborSet_toSubgraph_eq_two hx
  have h2 := L.classGraph_isCycles c ⟨y, hxy⟩
  have heq : p.toSubgraph.neighborSet x = (L.classGraph c).neighborSet x :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [h1, h2]) (Set.toFinite _)
  have : y ∈ p.toSubgraph.neighborSet x := by rw [heq]; exact hxy
  exact this

/-- The vertices reachable from `v` along edges of class `c`. -/
noncomputable def reach (c : Fin k) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun x => (L.classGraph c).Reachable v x

lemma mem_reach {c : Fin k} {v x : V} : x ∈ L.reach c v ↔ (L.classGraph c).Reachable v x := by
  classical
  unfold reach
  simp

lemma reach_eq_of_reachable {c : Fin k} {v x : V} (h : (L.classGraph c).Reachable v x) :
    L.reach c v = L.reach c x := by
  ext y
  rw [L.mem_reach, L.mem_reach]
  exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

/-- The candidate index set: pairs (class, component) where the component carries an edge. -/
noncomputable def indexSet : Finset (Fin k × Finset V) := by
  classical
  exact ((Finset.univ : Finset (Fin k × V)).filter
    (fun cv => ∃ w, (L.classGraph cv.1).Adj cv.2 w)).image (fun cv => (cv.1, L.reach cv.1 cv.2))

lemma mem_indexSet {s : Fin k × Finset V} :
    s ∈ L.indexSet ↔ ∃ c v, (∃ w, (L.classGraph c).Adj v w) ∧ (c, L.reach c v) = s := by
  classical
  unfold indexSet
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]

/-- A representative (class, vertex) of an index. -/
noncomputable def rep (s : L.indexSet) : Fin k × V :=
  ⟨Classical.choose ((L.mem_indexSet).mp s.2),
    Classical.choose (Classical.choose_spec ((L.mem_indexSet).mp s.2))⟩

lemma rep_spec (s : L.indexSet) :
    (∃ w, (L.classGraph (L.rep s).1).Adj (L.rep s).2 w) ∧
      ((L.rep s).1, L.reach (L.rep s).1 (L.rep s).2) = s.1 :=
  Classical.choose_spec (Classical.choose_spec ((L.mem_indexSet).mp s.2))

lemma exists_cycle (s : L.indexSet) :
    ∃ p : (L.classGraph (L.rep s).1).Walk (L.rep s).2 (L.rep s).2, p.IsCycle ∧
      p.toSubgraph.verts =
        ((L.classGraph (L.rep s).1).connectedComponentMk (L.rep s).2).supp := by
  obtain ⟨⟨w, hw⟩, -⟩ := L.rep_spec s
  exact (L.classGraph_isCycles _).exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (ConnectedComponent.mem_supp_iff _ _ |>.mpr rfl) ⟨w, hw⟩

/-- The chosen cycle of an index, in the class graph. -/
noncomputable def cycOf (s : L.indexSet) :
    (L.classGraph (L.rep s).1).Walk (L.rep s).2 (L.rep s).2 :=
  Classical.choose (L.exists_cycle s)

lemma cycOf_isCycle (s : L.indexSet) : (L.cycOf s).IsCycle :=
  (Classical.choose_spec (L.exists_cycle s)).1

lemma mem_support_cycOf {s : L.indexSet} {x : V} :
    x ∈ (L.cycOf s).support ↔ (L.classGraph (L.rep s).1).Reachable (L.rep s).2 x := by
  have h : (L.cycOf s).toSubgraph.verts = _ := (Classical.choose_spec (L.exists_cycle s)).2
  rw [← Walk.mem_verts_toSubgraph, h, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

lemma rep_eq_of_mem {s : L.indexSet} {x : V} (hx : x ∈ (L.cycOf s).support) :
    s.1 = ((L.rep s).1, L.reach (L.rep s).1 x) := by
  rw [← (L.rep_spec s).2, L.reach_eq_of_reachable ((L.mem_support_cycOf).mp hx)]

include L in
/-- **Proposition 2 (one direction).** A local colouring with `k` classes gives a `k`-ecd. -/
theorem hasKEcd : HasKEcd G k := by
  classical
  let ι := L.indexSet
  let e : Fin ι.card ≃ ι := ι.equivFin.symm
  refine ⟨{
    m := ι.card
    base := fun i => (L.rep (e i)).2
    cyc := fun i => (L.cycOf (e i)).mapLe (L.classGraph_le _)
    isCycle := fun i => (Walk.isCycle_mapLe _).mpr (L.cycOf_isCycle _)
    even := fun i => ?_
    partition := ?_
    colour := fun i => (L.rep (e i)).1
    proper := ?_ }⟩
  · rw [Walk.length_mapLe]
    refine even_length_of_alternating (L.cycOf_isCycle _) L.bit
      (fun x y h => L.bit_symm x y h.1) ?_
    intro x y y' hy hy' hne
    have a := hy.adj_sub
    have b := hy'.adj_sub
    exact L.distinct x y y' a.1 b.1 hne (a.2.trans b.2.symm)
  · intro e' he'
    induction e' using Sym2.ind with
    | _ x y =>
    have hxy : G.Adj x y := he'
    set c := L.cls x y with hc
    have hcxy : (L.classGraph c).Adj x y := ⟨hxy, rfl⟩
    have hs0 : (c, L.reach c x) ∈ ι := (L.mem_indexSet).mpr ⟨c, x, ⟨y, hcxy⟩, rfl⟩
    -- the index of the component of `x`
    have key : ∀ s : ι, s(x, y) ∈ (L.cycOf s).edges ↔ s.1 = (c, L.reach c x) := by
      intro s
      constructor
      · intro hmem
        have hadj := Walk.adj_of_mem_edges _ hmem
        have hcls : (L.rep s).1 = c := hadj.2.symm.trans hc.symm |>.symm ▸ rfl
        have hx : x ∈ (L.cycOf s).support := Walk.fst_mem_support_of_mem_edges _ hmem
        rw [L.rep_eq_of_mem hx]
        have : (L.rep s).1 = c := by
          have := hadj.2
          rw [← this]
        rw [this]
      · intro hs
        have h1 : ((L.rep s).1, L.reach (L.rep s).1 (L.rep s).2) = (c, L.reach c x) :=
          (L.rep_spec s).2.trans hs
        have hc' : (L.rep s).1 = c := congrArg Prod.fst h1
        have hr : L.reach (L.rep s).1 (L.rep s).2 = L.reach c x := congrArg Prod.snd h1
        have hxmem : x ∈ (L.cycOf s).support := by
          rw [L.mem_support_cycOf, ← L.mem_reach, hr]
          exact (L.mem_reach).mpr (Reachable.refl x)
        have hadj : (L.classGraph (L.rep s).1).Adj x y := by rw [hc']; exact hcxy
        have := L.toSubgraph_adj_of_mem (L.cycOf_isCycle s) hxmem hadj
        exact Walk.adj_toSubgraph_iff_mem_edges.mp this
    refine ⟨e.symm ⟨_, hs0⟩, ?_, ?_⟩
    · show s(x, y) ∈ ((L.cycOf (e (e.symm ⟨_, hs0⟩))).mapLe _).edges
      rw [Walk.edges_mapLe_eq_edges, Equiv.apply_symm_apply, key]
    · intro j hj
      have hj' : s(x, y) ∈ (L.cycOf (e j)).edges := by
        rwa [Walk.edges_mapLe_eq_edges] at hj
      rw [key] at hj'
      rw [Equiv.eq_symm_apply]
      exact Subtype.ext hj'
  · intro i j hij hcol v hvi hvj
    rw [Walk.support_mapLe_eq_support] at hvi hvj
    apply hij
    apply e.injective
    apply Subtype.ext
    rw [L.rep_eq_of_mem hvi, L.rep_eq_of_mem hvj, hcol]

end Construction

end LocalColouring

end EcdCirculants
