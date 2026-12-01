import EcdCirculants.Local

/-!
# The parity lower bound

Proposition 4 of Diko–Mazák (odd-order part): a `2d`-regular graph of odd order admits no
`d`-ecd.  More precisely every `k`-ecd of such a graph has `d + 1 ≤ k`.
-/

namespace EcdCirculants

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A cycle through `v` has exactly two edges at `v`. -/
lemma card_edges_at_eq_two {G : SimpleGraph V} {u : V} {p : G.Walk u u} (hp : p.IsCycle)
    {v : V} (hv : v ∈ p.support) :
    (p.edges.toFinset.filter (fun e => v ∈ e)).card = 2 := by
  classical
  have h2 := hp.ncard_neighborSet_toSubgraph_eq_two hv
  let N : Finset V := Finset.univ.filter (fun w => p.toSubgraph.Adj v w)
  have hN : N.card = 2 := by
    rw [← h2, ← Set.ncard_coe_finset]
    congr 1
    ext w
    simp [N]
  have himg : p.edges.toFinset.filter (fun e => v ∈ e) = N.image (fun w => s(v, w)) := by
    ext e
    simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_image, N, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨he, hve⟩
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
      exact ⟨w, Walk.adj_toSubgraph_iff_mem_edges.mpr he, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨Walk.adj_toSubgraph_iff_mem_edges.mp hw, Sym2.mem_mk_left v w⟩
  rw [himg, Finset.card_image_of_injective _ (fun w w' h => Sym2.congr_right.mp h), hN]

/-- **Parity lower bound.** -/
theorem le_of_hasKEcd {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 0 < d)
    (hreg : G.IsRegularOfDegree (2 * d)) (hodd : Odd (Fintype.card V)) {k : ℕ}
    (h : HasKEcd G k) : d + 1 ≤ k := by
  classical
  obtain ⟨D⟩ := h
  -- the cycles through `v`
  let T : V → Finset (Fin D.m) := fun v => Finset.univ.filter (fun i => v ∈ (D.cyc i).support)
  -- the cycle containing an edge
  have hidx : ∀ e ∈ G.edgeSet, ∃! i, e ∈ (D.cyc i).edges := D.partition
  have hT : ∀ v, (T v).card = d := by
    intro v
    let idx : Sym2 V → Fin D.m := fun e =>
      if he : e ∈ G.edgeSet then Classical.choose (hidx e he).exists else ⟨0, by
        have : 0 < (G.incidenceFinset v).card := by
          rw [G.card_incidenceFinset_eq_degree, hreg v]; lia
        obtain ⟨e, he⟩ := Finset.card_pos.mp this
        have he' : e ∈ G.edgeSet := (G.mem_incidenceFinset _ _ |>.mp he).1
        obtain ⟨i, -⟩ := hidx e he'
        exact lt_of_le_of_lt (Nat.zero_le _) i.2⟩
    have hidx_spec : ∀ e ∈ G.edgeSet, e ∈ (D.cyc (idx e)).edges := by
      intro e he
      have : idx e = Classical.choose (hidx e he).exists := dif_pos he
      rw [this]
      exact Classical.choose_spec (hidx e he).exists
    have hidx_eq : ∀ e ∈ G.edgeSet, ∀ i, e ∈ (D.cyc i).edges → idx e = i := by
      intro e he i hi
      exact ((hidx e he).unique (hidx_spec e he) hi)
    have hinc : (G.incidenceFinset v).card = 2 * d := by
      rw [G.card_incidenceFinset_eq_degree, hreg v]
    have hmaps : ∀ e ∈ G.incidenceFinset v, idx e ∈ T v := by
      intro e he
      have he' := (G.mem_incidenceFinset _ _).mp he
      have hm := hidx_spec e he'.1
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp he'.2
      exact Walk.fst_mem_support_of_mem_edges _ hm
    have hfib : ∀ i ∈ T v,
        ((G.incidenceFinset v).filter (fun e => idx e = i)).card = 2 := by
      intro i hi
      have hvi : v ∈ (D.cyc i).support := by simpa [T] using hi
      rw [← card_edges_at_eq_two (D.isCycle i) hvi]
      congr 1
      ext e
      simp only [Finset.mem_filter, List.mem_toFinset, G.mem_incidenceFinset]
      constructor
      · rintro ⟨⟨he, hve⟩, rfl⟩
        exact ⟨hidx_spec e he, hve⟩
      · rintro ⟨he, hve⟩
        have heG : e ∈ G.edgeSet := (D.cyc i).edges_subset_edgeSet he
        exact ⟨⟨heG, hve⟩, hidx_eq e heG i he⟩
    have := Finset.card_eq_sum_card_fiberwise hmaps
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hinc] at this
    lia
  -- colours of cycles through a vertex are distinct
  have hinj : ∀ v, Set.InjOn D.colour (T v) := by
    intro v i hi j hj hij
    by_contra hne
    have hvi : v ∈ (D.cyc i).support := by simpa [T] using hi
    have hvj : v ∈ (D.cyc j).support := by simpa [T] using hj
    exact D.proper i j hne hij v hvi hvj
  have hdk : d ≤ k := by
    obtain ⟨v⟩ : Nonempty V := by
      rw [← Fintype.card_pos_iff]; exact hodd.pos
    have := Finset.card_le_card_of_injOn D.colour (fun i _ => Finset.mem_univ (D.colour i))
      (hinj v)
    rw [hT v, Finset.card_univ, Fintype.card_fin] at this
    exact this
  refine Nat.succ_le_of_lt (lt_of_le_of_ne hdk ?_)
  intro hkd
  subst hkd
  -- every vertex lies on a cycle of colour `0`
  let c0 : Fin d := ⟨0, hd⟩
  have hcover : ∀ v, ∃ i ∈ T v, D.colour i = c0 := by
    intro v
    have hsurj := Finset.surj_on_of_inj_on_of_card_le (s := T v) (t := Finset.univ)
      (fun i _ => D.colour i) (fun i _ => Finset.mem_univ _)
      (fun i j hi hj h => hinj v hi hj h) (by rw [Finset.card_univ, Fintype.card_fin, hT v])
    obtain ⟨i, hi, h⟩ := hsurj c0 (Finset.mem_univ _)
    exact ⟨i, hi, h.symm⟩
  let I0 : Finset (Fin D.m) := Finset.univ.filter (fun i => D.colour i = c0)
  have hunion : (Finset.univ : Finset V) = I0.biUnion (fun i => (D.cyc i).support.toFinset) := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_biUnion, List.mem_toFinset, true_iff, I0,
      Finset.mem_filter]
    obtain ⟨i, hi, hc⟩ := hcover v
    exact ⟨i, by simpa using hc, by simpa [T] using hi⟩
  have hdisj : (I0 : Set (Fin D.m)).PairwiseDisjoint (fun i => (D.cyc i).support.toFinset) := by
    intro i hi j hj hij
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, I0] at hi hj
    rw [Function.onFun, Finset.disjoint_left]
    intro v hvi hvj
    exact D.proper i j hij (hi.trans hj.symm) v (List.mem_toFinset.mp hvi)
      (List.mem_toFinset.mp hvj)
  have hcard : Fintype.card V = ∑ i ∈ I0, (D.cyc i).length := by
    rw [← Finset.card_univ, hunion, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl (fun i _ => LocalColouring.card_support_toFinset (D.isCycle i))
  have heven : Even (Fintype.card V) := by
    rw [hcard]
    exact Finset.even_sum _ (fun i _ => D.even i)
  exact (Nat.not_even_iff_odd.mpr hodd) heven

end EcdCirculants
