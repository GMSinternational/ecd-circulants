import EcdCirculants.BlockPair
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# From an even cycle decomposition to a local colouring

The converse of `Local.lean` for circulants.  If `C_m(L)` admits an ecd with `|L| + 1` classes and
`m` is odd, one of the classes misses a vertex.  With this class as the last one, the decomposition
is a `BlockColouring` whose last class is supported in a proper subset of `ZMod m`
(`exists_blockColouring_of_hasKEcd`).
-/

namespace EcdCirculants

open SimpleGraph

section

variable {V : Type*} {G : SimpleGraph V}

/-- The edges of a cycle of even length can be coloured alternately with two colours. -/
lemma exists_alternating_bits {u : V} {p : G.Walk u u} (hp : p.IsCycle) (he : Even p.length) :
    ∃ b : Sym2 V → Bool, ∀ e ∈ p.edges, ∀ e' ∈ p.edges, e ≠ e' → ∀ v, v ∈ e → v ∈ e' →
      b e ≠ b e' := by
  classical
  refine ⟨fun e => decide (p.edges.idxOf e % 2 = 0), fun e h e' h' hne v hv hv' => ?_⟩
  have key : ∀ e ∈ p.edges, v ∈ e → p.edges.idxOf e < p.length ∧
      (p.getVert (p.edges.idxOf e) = v ∨ p.getVert (p.edges.idxOf e + 1) = v) := by
    intro e h hv
    have hi : p.edges.idxOf e < p.edges.length := List.idxOf_lt_length_iff.mpr h
    have hi' : p.edges.idxOf e < p.length := by rwa [Walk.length_edges] at hi
    refine ⟨hi', ?_⟩
    have h1 : p.edges[p.edges.idxOf e] = e := List.getElem_idxOf hi
    have h2 : ∀ k (hk : k < p.edges.length),
        p.edges[k] = s(p.getVert k, p.getVert (k + 1)) := fun k hk => by
      rw [Walk.getElem_edges_eq_edge_getElem_darts, Walk.darts_getElem_eq_getVert]
      rfl
    have hv : v ∈ p.edges[p.edges.idxOf e] := h1.symm ▸ hv
    rw [h2, Sym2.mem_iff] at hv
    exact hv.imp Eq.symm Eq.symm
  obtain ⟨l, k⟩ := key e h hv
  obtain ⟨l', k'⟩ := key e' h' hv'
  have hij : p.edges.idxOf e ≠ p.edges.idxOf e' := fun hh => hne (by
    have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr h)
    have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr h')
    rw [← h1, ← h2]; simp only [hh])
  intro hb
  have hb := decide_eq_decide.mp hb
  generalize p.edges.idxOf e = i at *
  generalize p.edges.idxOf e' = j at *
  -- two positions of `v` agree, up to the identification of `0` and `p.length`
  have hpos : ∀ x y, x ≤ p.length → y ≤ p.length → p.getVert x = v → p.getVert y = v →
      x = y ∨ (x = 0 ∧ y = p.length) ∨ (x = p.length ∧ y = 0) := by
    intro x y hx hy ex ey
    have h3 := hp.three_le_length
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · rcases Nat.eq_zero_or_pos y with rfl | hy0
      · exact Or.inl rfl
      · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
        refine hp.getVert_injOn (by simp only [Set.mem_ofPred_eq]; lia)
          (by simp only [Set.mem_ofPred_eq]; lia) ?_
        rw [ey, ← ex]; simp
    · rcases Nat.eq_zero_or_pos y with rfl | hy0
      · refine Or.inr (Or.inr ⟨?_, rfl⟩)
        refine hp.getVert_injOn (by simp only [Set.mem_ofPred_eq]; lia)
          (by simp only [Set.mem_ofPred_eq]; lia) ?_
        rw [ex, ← ey]; simp
      · exact Or.inl (hp.getVert_injOn (by simp only [Set.mem_ofPred_eq]; lia)
          (by simp only [Set.mem_ofPred_eq]; lia) (ex.trans ey.symm))
  obtain ⟨c, hc⟩ := he
  have hpar : i % 2 ≠ j % 2 := by
    rcases k with k | k <;> rcases k' with k' | k' <;>
      rcases hpos _ _ (by lia) (by lia) k k' with h | ⟨h, h'⟩ | ⟨h, h'⟩ <;> lia
  lia

lemma mem_support_of_edge {u v : V} {p : G.Walk u u} {e : Sym2 V} (he : e ∈ p.edges)
    (hv : v ∈ e) : v ∈ p.support := by
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
  exact p.fst_mem_support_of_mem_edges he

/-- In a graph of odd order, every colour of an ecd misses a vertex. -/
lemma KEcd.exists_missed [Fintype V] {k : ℕ} (hodd : Odd (Fintype.card V)) (D : KEcd G k)
    (c : Fin k) : ∃ v, ∀ i, D.colour i = c → v ∉ (D.cyc i).support := by
  classical
  by_contra hcon
  push Not at hcon
  let I : Finset (Fin D.m) := Finset.univ.filter fun i => D.colour i = c
  have hunion : (Finset.univ : Finset V) = I.biUnion fun i => (D.cyc i).support.toFinset := by
    ext v
    obtain ⟨i, hi, hv⟩ := hcon v
    simp only [Finset.mem_univ, Finset.mem_biUnion, List.mem_toFinset, true_iff]
    exact ⟨i, by simpa [I] using hi, hv⟩
  have hdisj : (I : Set (Fin D.m)).PairwiseDisjoint fun i => (D.cyc i).support.toFinset := by
    intro i hi j hj hij
    have hi : D.colour i = c := by simpa [I] using hi
    have hj : D.colour j = c := by simpa [I] using hj
    rw [Function.onFun, Finset.disjoint_left]
    intro v hvi hvj
    exact D.proper i j hij (hi.trans hj.symm) v (List.mem_toFinset.mp hvi)
      (List.mem_toFinset.mp hvj)
  refine Nat.not_even_iff_odd.mpr hodd ?_
  rw [← Finset.card_univ, hunion, Finset.card_biUnion hdisj]
  refine Finset.even_sum _ fun i _ => ?_
  rw [LocalColouring.card_support_toFinset (D.isCycle i)]
  exact D.even i

end

/-- **From an ecd to a local colouring.** Let `C_m(L)` be a circulant of odd order that admits an
ecd with `|L| + 1` classes. Then it has a local colouring with `|L|` classes and a last class that
misses a vertex.

**偶サイクル分解から局所的な彩色へ。** 奇数位数の巡回グラフ `C_m(L)` が、`|L| + 1` 個の類による
偶サイクル分解を持つとする。このとき、`|L|` 個の類と、ある頂点を通らない最後の類による局所的な彩色が
ある。 -/
theorem exists_blockColouring_of_hasKEcd {m : ℕ} [NeZero m] {L : Finset ℕ} (hL : GoodJumps m L)
    (h : HasKEcd (C m L) (L.card + 1)) :
    ∃ S : Finset (ZMod m), (∃ x, x ∉ S) ∧ Nonempty (BlockColouring m L L.card S) := by
  classical
  obtain ⟨D⟩ := h
  let c0 : Fin (L.card + 1) := 0
  obtain ⟨x, hx⟩ := D.exists_missed (by rw [ZMod.card]; exact hL.odd) c0
  -- the edge at `w` in direction `(j, σ)`
  let E : ZMod m → ℕ → Bool → Sym2 (ZMod m) := fun w j σ =>
    if σ then s(w, w + j) else s(w - j, w - j + j)
  have hE : ∀ w j (hj : j ∈ L) σ, E w j σ = s(w, nbr (J := L) w (⟨j, hj⟩, σ)) := by
    intro w j hj σ
    cases σ
    · simp only [E, nbr, Bool.false_eq_true, if_false, sub_add_cancel]
      exact Sym2.eq_swap
    · simp only [E, nbr, if_true]
  have hEG : ∀ w, ∀ j ∈ L, ∀ σ, E w j σ ∈ (C m L).edgeSet := fun w j hj σ => by
    rw [hE w j hj, mem_edgeSet]
    exact (adj_iff_exists_nbr hL).mpr ⟨_, rfl⟩
  have hEw : ∀ w, ∀ j ∈ L, ∀ σ, w ∈ E w j σ := fun w j hj σ => by
    rw [hE w j hj]; exact Sym2.mem_mk_left _ _
  have hEne : ∀ w, ∀ j ∈ L, ∀ j' ∈ L, ∀ σ σ', (j, σ) ≠ (j', σ') → E w j σ ≠ E w j' σ' := by
    intro w j hj j' hj' σ σ' hne he
    rw [hE w j hj, hE w j' hj'] at he
    have := nbr_injective hL w (Sym2.congr_right.mp he)
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at this
    exact hne (Prod.ext this.1 this.2)
  have hEex : ∀ w, ∀ e ∈ (C m L).edgeSet, w ∈ e → ∃ j ∈ L, ∃ σ, e = E w j σ := by
    intro w e he hw
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hw
    obtain ⟨⟨⟨j, hj⟩, σ⟩, rfl⟩ := (adj_iff_exists_nbr hL).mp ((mem_edgeSet _).mp he)
    exact ⟨j, hj, σ, (hE w j hj σ).symm⟩
  -- the cycle through an edge, and the alternating bits
  have hm0 : ∀ e ∈ (C m L).edgeSet, ∃ i, e ∈ (D.cyc i).edges := fun e he =>
    (D.partition e he).exists
  choose b hb using fun i => exists_alternating_bits (D.isCycle i) (D.even i)
  let ψ : Sym2 (ZMod m) → Option (Fin L.card) × Bool := fun e =>
    if he : e ∈ (C m L).edgeSet then
      (finSuccEquiv' c0 (D.colour (hm0 e he).choose), b (hm0 e he).choose e) else (none, false)
  have hψ : ∀ e (he : e ∈ (C m L).edgeSet) i, e ∈ (D.cyc i).edges →
      ψ e = (finSuccEquiv' c0 (D.colour i), b i e) := by
    intro e he i hi
    have : (hm0 e he).choose = i := (D.partition e he).unique (hm0 e he).choose_spec hi
    simp only [ψ, dif_pos he, this]
  have hf : ∀ w j σ, hc (fun j w => ψ s(w, w + j)) w j σ = ψ (E w j σ) := by
    intro w j σ
    cases σ <;> simp [hc, E]
  refine ⟨Finset.univ.filter fun w => ∃ i, D.colour i = c0 ∧ w ∈ (D.cyc i).support,
    ⟨x, fun hx' => ?_⟩, ⟨⟨fun j w => ψ s(w, w + j), ?_, ?_, ?_⟩⟩⟩
  · obtain ⟨i, hi, hs⟩ := (Finset.mem_filter.mp hx').2
    exact hx i hi hs
  · intro w j hj σ
    have he := hEG w j hj σ
    obtain ⟨i, hi⟩ := hm0 _ he
    have hw : w ∈ (D.cyc i).support := mem_support_of_edge hi (hEw w j hj σ)
    have h2 := card_edges_at_eq_two (D.isCycle i) hw
    obtain ⟨e', he', hne⟩ := Finset.exists_mem_ne (by rw [h2]; norm_num) (E w j σ)
    obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he'
    have he1 := List.mem_toFinset.mp he1
    have heG := (D.cyc i).edges_subset_edgeSet he1
    obtain ⟨j', hj', σ', rfl⟩ := hEex w e' heG he2
    refine ⟨j', hj', σ', fun h => hne ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      rw [h1, h2]
    · rw [hf, hf, hψ _ heG i he1, hψ _ he i hi]
  · intro w j hj j' hj' σ σ' hne hcl
    have he := hEG w j hj σ
    have he' := hEG w j' hj' σ'
    obtain ⟨i, hi⟩ := hm0 _ he
    obtain ⟨i', hi'⟩ := hm0 _ he'
    rw [hf, hf, hψ _ he i hi, hψ _ he' i' hi'] at hcl ⊢
    have hcol : D.colour i = D.colour i' := (finSuccEquiv' c0).injective hcl
    have hii : i = i' := by
      by_contra hii
      exact D.proper i i' hii hcol w (mem_support_of_edge hi (hEw w j hj σ))
        (mem_support_of_edge hi' (hEw w j' hj' σ'))
    subst hii
    exact hb i _ hi _ hi' (hEne w j hj j' hj' σ σ' hne) w (hEw w j hj σ) (hEw w j' hj' σ')
  · intro w j hj σ hn
    have he := hEG w j hj σ
    obtain ⟨i, hi⟩ := hm0 _ he
    rw [hf, hψ _ he i hi] at hn
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, ?_,
      mem_support_of_edge hi (hEw w j hj σ)⟩
    exact (finSuccEquiv' c0).injective (hn.trans (finSuccEquiv'_at c0).symm)

end EcdCirculants
