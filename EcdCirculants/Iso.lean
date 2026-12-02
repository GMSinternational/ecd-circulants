import EcdCirculants.Circulant

/-!
# Invariance of the ecd index under graph isomorphism

The ecd index is an isomorphism invariant.  For circulants this is used with the isomorphisms
`v ↦ u v` given by units `u` of `ZMod n`, which map `C_n(J)` to `C_n(K)` whenever `±u J = ±K`.
-/

namespace EcdCirculants

open SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}

/-- A `k`-ecd can be transported along a graph isomorphism. -/
theorem hasKEcd_of_iso (f : G ≃g G') {k : ℕ} (h : HasKEcd G k) : HasKEcd G' k := by
  classical
  obtain ⟨D⟩ := h
  have hinj : Function.Injective f.toHom := f.injective
  refine ⟨{
    m := D.m
    base := fun i => f (D.base i)
    cyc := fun i => (D.cyc i).map f.toHom
    isCycle := fun i => (Walk.map_isCycle_iff_of_injective hinj).mpr (D.isCycle i)
    even := fun i => by rw [Walk.length_map]; exact D.even i
    partition := ?_
    colour := D.colour
    proper := ?_ }⟩
  · intro e he
    have he' : Sym2.map f.symm e ∈ G.edgeSet := by
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Sym2.map_mk, mem_edgeSet]
        exact f.symm.map_adj_iff.mpr he
    have hmap : ∀ i, e ∈ ((D.cyc i).map f.toHom).edges ↔ Sym2.map f.symm e ∈ (D.cyc i).edges := by
      intro i
      rw [Walk.edges_map, List.mem_map]
      constructor
      · rintro ⟨e0, he0, rfl⟩
        have : Sym2.map f.symm (Sym2.map f.toHom e0) = e0 := by
          induction e0 using Sym2.ind with
          | _ x y => simp
        rw [this]; exact he0
      · intro hm
        refine ⟨_, hm, ?_⟩
        induction e using Sym2.ind with
        | _ x y => simp
    obtain ⟨i, hi, huniq⟩ := D.partition _ he'
    refine ⟨i, (hmap i).mpr hi, fun j hj => huniq j ((hmap j).mp hj)⟩
  · intro i j hij hc v hvi hvj
    rw [Walk.support_map, List.mem_map] at hvi hvj
    obtain ⟨x, hx, rfl⟩ := hvi
    obtain ⟨y, hy, hxy⟩ := hvj
    have : y = x := hinj hxy
    subst this
    exact D.proper i j hij hc y hx hy

/-- The ecd index is an isomorphism invariant. -/
theorem ecdIndexEq_of_iso (f : G ≃g G') {k : ℕ} (h : EcdIndexEq G k) : EcdIndexEq G' k :=
  ⟨hasKEcd_of_iso f h.1, fun k' hk' => h.2 k' (hasKEcd_of_iso f.symm hk')⟩

/-- Multiplication by a unit maps `C_n(J)` isomorphically onto `C_n(K)` when `±u J = ±K`. -/
def circulantIsoMul {n : ℕ} (u : (ZMod n)ˣ) (J K : Finset ℕ)
    (h : ∀ z : ZMod n, (z ∈ jumps n K ∨ -z ∈ jumps n K) ↔
      (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * z ∈ jumps n J ∨
        -(((u⁻¹ : (ZMod n)ˣ) : ZMod n) * z) ∈ jumps n J)) :
    C n J ≃g C n K where
  toFun v := (u : ZMod n) * v
  invFun v := ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * v
  left_inv v := by simp [← mul_assoc]
  right_inv v := by simp [← mul_assoc]
  map_rel_iff' := by
    intro x y
    simp only [Equiv.coe_fn_mk, C, circulantGraph_adj]
    have hu : ∀ a b : ZMod n, (u : ZMod n) * a = (u : ZMod n) * b ↔ a = b :=
      fun a b => ⟨fun h => by simpa using congrArg (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * ·) h,
        fun h => by rw [h]⟩
    have key := h ((u : ZMod n) * (x - y))
    have e1 : ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * ((u : ZMod n) * (x - y)) = x - y := by
      simp [← mul_assoc]
    rw [e1] at key
    have e2 : (u : ZMod n) * x - (u : ZMod n) * y = (u : ZMod n) * (x - y) := by ring
    have e3 : (u : ZMod n) * y - (u : ZMod n) * x = -((u : ZMod n) * (x - y)) := by ring
    have e4 : y - x = -(x - y) := by ring
    rw [e2, e3, e4, key, hu]

end EcdCirculants
