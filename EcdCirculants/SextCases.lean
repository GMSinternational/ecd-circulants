import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Fin.Basic
import EcdCirculants.Instances.SextA
import EcdCirculants.Instances.SextB
import EcdCirculants.Instances.SextC
import EcdCirculants.Instances.SextD
import EcdCirculants.Instances.SextE

/-!
# The cases of `SextOrders.lean` in terms of indices
-/

namespace EcdCirculants

lemma sextCheck_all : ∀ a ∈ ordVals, sextCheck a = true := by
  intro a ha
  have hA := List.all_eq_true.mp sextA
  have hB := List.all_eq_true.mp sextB
  have hC := List.all_eq_true.mp sextC
  have hD := List.all_eq_true.mp sextD
  have hE := List.all_eq_true.mp sextE
  have : a ∈ [3] ∨ a ∈ [5] ∨ a ∈ [7] ∨ a ∈ [9, 11] ∨
      a ∈ [13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by
    simp only [ordVals, List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
    lia
  rcases this with h | h | h | h | h
  exacts [hA a h, hB a h, hC a h, hD a h, hE a h]

/-- Six orders in nondecreasing order: three disjoint large pairs, or four orders without a large
pair, or a small least common multiple. -/
lemma sext_cases (t : Fin 6 → ℕ) (htv : ∀ i, t i ∈ ordVals) (htm : ∀ i j, i ≤ j → t i ≤ t j)
    (h33 : ¬ (t 0 = 3 ∧ t 1 = 3)) :
    (∃ i₁ i₂ i₃ i₄ i₅ i₆ : Fin 6, (∀ i, i ∈ [i₁, i₂, i₃, i₄, i₅, i₆]) ∧
      [i₁, i₂, i₃, i₄, i₅, i₆].Nodup ∧ lg (t i₁) (t i₂) = true ∧ lg (t i₃) (t i₄) = true ∧
        lg (t i₅) (t i₆) = true) ∨
    (∃ i₁ i₂ j₁ j₂ j₃ j₄ : Fin 6, (∀ i, i ∈ [i₁, i₂, j₁, j₂, j₃, j₄]) ∧
      [i₁, i₂, j₁, j₂, j₃, j₄].Nodup ∧ sm4 (t j₁) (t j₂) (t j₃) (t j₄) = true) ∨
    low6 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) = true := by
  have hchk := sextCheck_all _ (htv 0)
  simp only [sextCheck, List.all_eq_true, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true,
    beq_iff_eq] at hchk
  have s1 := (hchk _ (htv 1)).resolve_left (fun h => h.elim (htm 0 1 (by decide)).not_gt h33)
  have s2 := (s1 _ (htv 2)).resolve_left (htm 1 2 (by decide)).not_gt
  have s3 := (s2 _ (htv 3)).resolve_left (htm 2 3 (by decide)).not_gt
  have s4 := (s3 _ (htv 4)).resolve_left (htm 3 4 (by decide)).not_gt
  have s5 := (s4 _ (htv 5)).resolve_left (htm 4 5 (by decide)).not_gt
  rcases s5 with (h | h) | h
  · simp only [pm6, pm4, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ((((⟨h1, ((⟨h2, h3⟩ | ⟨h2, h3⟩) | ⟨h2, h3⟩)⟩ | ⟨h1, ((⟨h2, h3⟩ | ⟨h2, h3⟩) | ⟨h2, h3⟩)⟩) | ⟨h1, ((⟨h2, h3⟩ | ⟨h2, h3⟩) | ⟨h2, h3⟩)⟩) | ⟨h1, ((⟨h2, h3⟩ | ⟨h2, h3⟩) | ⟨h2, h3⟩)⟩) | ⟨h1, ((⟨h2, h3⟩ | ⟨h2, h3⟩) | ⟨h2, h3⟩)⟩)
    · exact Or.inl ⟨0, 1, 2, 3, 4, 5, by decide, by decide, h1, h2, h3⟩
    · exact Or.inl ⟨0, 1, 2, 4, 3, 5, by decide, by decide, h1, h2, h3⟩
    · exact Or.inl ⟨0, 1, 2, 5, 3, 4, by decide, by decide, h1, h2, h3⟩
    · exact Or.inl ⟨0, 2, 1, 3, 4, 5, by decide, by decide, h1, h2, h3⟩
    · exact Or.inl ⟨0, 2, 1, 4, 3, 5, by decide, by decide, h1, h2, h3⟩
    · exact Or.inl ⟨0, 2, 1, 5, 3, 4, by decide, by decide, h1, h2, h3⟩
    · exact Or.inl ⟨0, 3, 1, 2, 4, 5, by decide, by decide, h1, h2, h3⟩
    · exact Or.inl ⟨0, 3, 1, 4, 2, 5, by decide, by decide, h1, h2, h3⟩
    · exact Or.inl ⟨0, 3, 1, 5, 2, 4, by decide, by decide, h1, h2, h3⟩
    · exact Or.inl ⟨0, 4, 1, 2, 3, 5, by decide, by decide, h1, h2, h3⟩
    · exact Or.inl ⟨0, 4, 1, 3, 2, 5, by decide, by decide, h1, h2, h3⟩
    · exact Or.inl ⟨0, 4, 1, 5, 2, 3, by decide, by decide, h1, h2, h3⟩
    · exact Or.inl ⟨0, 5, 1, 2, 3, 4, by decide, by decide, h1, h2, h3⟩
    · exact Or.inl ⟨0, 5, 1, 3, 2, 4, by decide, by decide, h1, h2, h3⟩
    · exact Or.inl ⟨0, 5, 1, 4, 2, 3, by decide, by decide, h1, h2, h3⟩
  · simp only [quad6, Bool.or_eq_true] at h
    rcases h with ((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
    · exact Or.inr (Or.inl ⟨4, 5, 0, 1, 2, 3, by decide, by decide, h⟩)
    · exact Or.inr (Or.inl ⟨3, 5, 0, 1, 2, 4, by decide, by decide, h⟩)
    · exact Or.inr (Or.inl ⟨3, 4, 0, 1, 2, 5, by decide, by decide, h⟩)
    · exact Or.inr (Or.inl ⟨2, 5, 0, 1, 3, 4, by decide, by decide, h⟩)
    · exact Or.inr (Or.inl ⟨2, 4, 0, 1, 3, 5, by decide, by decide, h⟩)
    · exact Or.inr (Or.inl ⟨2, 3, 0, 1, 4, 5, by decide, by decide, h⟩)
    · exact Or.inr (Or.inl ⟨1, 5, 0, 2, 3, 4, by decide, by decide, h⟩)
    · exact Or.inr (Or.inl ⟨1, 4, 0, 2, 3, 5, by decide, by decide, h⟩)
    · exact Or.inr (Or.inl ⟨1, 3, 0, 2, 4, 5, by decide, by decide, h⟩)
    · exact Or.inr (Or.inl ⟨1, 2, 0, 3, 4, 5, by decide, by decide, h⟩)
    · exact Or.inr (Or.inl ⟨0, 5, 1, 2, 3, 4, by decide, by decide, h⟩)
    · exact Or.inr (Or.inl ⟨0, 4, 1, 2, 3, 5, by decide, by decide, h⟩)
    · exact Or.inr (Or.inl ⟨0, 3, 1, 2, 4, 5, by decide, by decide, h⟩)
    · exact Or.inr (Or.inl ⟨0, 2, 1, 3, 4, 5, by decide, by decide, h⟩)
    · exact Or.inr (Or.inl ⟨0, 1, 2, 3, 4, 5, by decide, by decide, h⟩)
  · exact Or.inr (Or.inr h)

end EcdCirculants
