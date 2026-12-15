import EcdCirculants.ThreeSquareBColour
import EcdCirculants.ThreePair

/-!
# Pairs `(a, n/3)` with `3 ∣ a`

For `n = 3d` (`d ≥ 13` odd, `3 ∤ d`) and `a = 3e` with `e` coprime to `d`, the pair `(a, d)` has
a local 3-colouring with class `2` on at most `4` vertices: the image of `c3Colouring` under
multiplication by a unit `u ≡ e (mod d)`, `3 ∤ u`, followed (if `u ≡ 2 mod 3`) by a sign change
of the second jump.
-/

namespace EcdCirculants

/-- **Pairs `(3e, n/3)`.** -/
theorem exists_pairColouring_third3 {d a : ℕ} (hd : 13 ≤ d) (hdo : Odd d) (h3 : ¬ 3 ∣ d)
    (ha0 : 0 < a) (ha2 : 2 * a < 3 * d) (ha3 : 3 ∣ a) (hcop : Nat.Coprime a d) :
    ∃ S : Finset (ZMod (3 * d)), S.card ≤ 4 ∧ Nonempty (PairColouring (3 * d) (a, d) S) := by
  classical
  have hn : NeZero (3 * d) := ⟨by lia⟩
  obtain ⟨e, rfl⟩ := ha3
  have hed : Nat.Coprime e d := Nat.Coprime.coprime_dvd_left (Dvd.intro_left 3 rfl) hcop
  -- a unit `u = e + k d` with `3 ∤ u`
  obtain ⟨k, hk⟩ : ∃ k, (e + k * d) % 3 = 1 ∨ (e + k * d) % 3 = 2 := by
    by_cases h0 : e % 3 = 0
    · exact ⟨1, by lia⟩
    · exact ⟨0, by lia⟩
  set u := e + k * d with hu
  have hu3 : Nat.Coprime u 3 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]; lia
  have hud : Nat.Coprime u d := by
    rw [hu, Nat.coprime_add_mul_right_left]; exact hed
  have hu3d : Nat.Coprime u (3 * d) := Nat.Coprime.mul_right hu3 hud
  let U : (ZMod (3 * d))ˣ := ZMod.unitOfCoprime u hu3d
  have hU : (U : ZMod (3 * d)) = u := ZMod.coe_unitOfCoprime u hu3d
  have hS4 : (c3Set d).card ≤ 4 := by
    unfold c3Set; exact (Finset.card_insert_le _ _).trans (by
      exact Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp)))))
  have h3d : (3 : ℕ) ≠ d := by lia
  have had : 3 * e ≠ d := by lia
  have ha : (((3 * e : ℕ)) : ZMod (3 * d)) = (U : ZMod (3 * d)) * ((3 : ℕ) : ZMod (3 * d)) := by
    rw [hU, hu]
    have : ((3 * d : ℕ) : ZMod (3 * d)) = 0 := ZMod.natCast_self _
    push_cast at this ⊢
    linear_combination (-k : ZMod (3 * d)) * this
  rcases hk with h | h
  · refine ⟨_, Finset.card_image_le.trans hS4,
      ⟨(c3Colouring hd hdo h3).scale h3d had U ha ?_⟩⟩
    rw [hU, natCast_mul_d_eq h]
  · have h2d : 3 * e ≠ 2 * d := by lia
    have hb : (((2 * d : ℕ)) : ZMod (3 * d)) = (U : ZMod (3 * d)) * ((d : ℕ) : ZMod (3 * d)) := by
      rw [hU]
      have e1 := natCast_neg_mul_d_eq (d := d) h
      have : ((3 * d : ℕ) : ZMod (3 * d)) = 0 := ZMod.natCast_self _
      push_cast at this ⊢
      linear_combination e1 + this
    have F := ((c3Colouring hd hdo h3).scale h3d h2d U ha hb).swap
    have hneg : ((d : ℕ) : ZMod (3 * d)) = -((2 * d : ℕ) : ZMod (3 * d)) := by
      have : ((3 * d : ℕ) : ZMod (3 * d)) = 0 := ZMod.natCast_self _
      push_cast at this ⊢
      linear_combination this
    exact ⟨_, Finset.card_image_le.trans hS4, ⟨(F.negFst (by lia) (by lia) hneg).swap⟩⟩

end EcdCirculants
