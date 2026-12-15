import EcdCirculants.ThreeSquare
import EcdCirculants.PairMap
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Pairs `(a, n/3)` with `a` a unit

For `n = 3d` (`d ≥ 5` odd) and `a` coprime to `n`, the 4-regular circulant on the pair `(a, d)`
has a local 3-colouring whose class `2` lies in a set of at most `4` vertices.  It is the image of
`sqColouring` under multiplication by `±a`, because `a d ≡ ±d (mod 3d)`.
-/

namespace EcdCirculants

lemma natCast_mul_d_eq {d a : ℕ} (h : a % 3 = 1) :
    ((a : ZMod (3 * d)) * ((d : ℕ) : ZMod (3 * d))) = ((d : ℕ) : ZMod (3 * d)) := by
  rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']
  have : a * d = d + 3 * d * (a / 3) := by
    obtain ⟨k, hk⟩ : ∃ k, a = 3 * k + 1 := ⟨a / 3, by omega⟩
    subst hk
    rw [show (3 * k + 1) / 3 = k by omega]
    ring
  rw [this, Nat.add_mul_mod_self_left]

lemma natCast_neg_mul_d_eq {d a : ℕ} (h : a % 3 = 2) :
    (-(a : ZMod (3 * d)) * ((d : ℕ) : ZMod (3 * d))) = ((d : ℕ) : ZMod (3 * d)) := by
  have h3 : ((a * d + d : ℕ) : ZMod (3 * d)) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    refine ⟨a / 3 + 1, ?_⟩
    obtain ⟨k, hk⟩ : ∃ k, a = 3 * k + 2 := ⟨a / 3, by omega⟩
    subst hk
    rw [show (3 * k + 2) / 3 = k by omega]
    ring
  push_cast at h3
  linear_combination -h3

/-- **Pairs `(a, n/3)`.** -/
theorem exists_pairColouring_third {d a : ℕ} (hd : 5 ≤ d) (hdo : Odd d)
    (ha2 : 2 * a < 3 * d) (hcop : Nat.Coprime a (3 * d)) :
    ∃ S : Finset (ZMod (3 * d)), S.card ≤ 4 ∧ Nonempty (PairColouring (3 * d) (a, d) S) := by
  classical
  have hn : NeZero (3 * d) := ⟨by lia⟩
  have h1d : (1 : ℕ) ≠ d := by lia
  have had : a ≠ d := by
    rintro rfl
    have := Nat.Coprime.coprime_dvd_right (Dvd.intro_left 3 rfl) hcop
    simp at this; lia
  have hS4 : (sqSet d).card ≤ 4 := by
    unfold sqSet; exact (Finset.card_insert_le _ _).trans (by
      exact Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp)))))
  have ha3 : a % 3 = 1 ∨ a % 3 = 2 := by
    have h3 : Nat.Coprime a 3 := Nat.Coprime.coprime_dvd_right (Dvd.intro d rfl) hcop
    have : a % 3 ≠ 0 := by
      intro h0
      have : 3 ∣ a := Nat.dvd_of_mod_eq_zero h0
      have := Nat.Coprime.coprime_dvd_left this h3
      norm_num at this
    lia
  let u : (ZMod (3 * d))ˣ := ZMod.unitOfCoprime a hcop
  have hu : (u : ZMod (3 * d)) = a := ZMod.coe_unitOfCoprime a hcop
  rcases ha3 with h | h
  · refine ⟨_, Finset.card_image_le.trans hS4, ⟨(sqColouring hd hdo).scale h1d had u ?_ ?_⟩⟩
    · rw [hu]; simp
    · rw [hu, natCast_mul_d_eq h]
  · -- multiply by `-a`, then flip the first jump back to `a`
    have ha' : 3 * d - a ≠ d := by lia
    have hneg : (((3 * d - a : ℕ)) : ZMod (3 * d)) = -(a : ZMod (3 * d)) := by
      rw [Nat.cast_sub (by lia), ZMod.natCast_self, zero_sub]
    refine ⟨_, Finset.card_image_le.trans hS4,
      ⟨((sqColouring hd hdo).scale h1d ha' (-u) ?_ ?_).negFst ha' had ?_⟩⟩
    · rw [Units.val_neg, hu, hneg]; simp
    · rw [Units.val_neg, hu, natCast_neg_mul_d_eq h]
    · rw [hneg, neg_neg]

end EcdCirculants
