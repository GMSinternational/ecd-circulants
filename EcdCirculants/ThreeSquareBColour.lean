import EcdCirculants.ThreeSquareB

/-!
# `C_{3d}(3, d)`: the pair colouring

From the local check `c3_local1` / `c3_local5` (generated) to a `PairColouring` on the pair
`(3, d)` with class `2` in the 4-cycle `{0, 3, d, d + 3}`.
-/

namespace EcdCirculants

/-- Coordinates of `v - 3`. -/
lemma coords_sub_three {d x t : ℕ} (hd : 3 ≤ d) (hx : x < d) (ht : t < 3) :
    (x + d * t + (3 * d - 3)) % (3 * d) % d = c3Prev d x ∧
      (x + d * t + (3 * d - 3)) % (3 * d) / d = c3PrevT x t := by
  unfold c3Prev c3PrevT
  by_cases h3 : x < 3
  · rw [if_pos h3, if_pos h3]
    interval_cases t
    · rw [show x + d * 0 + (3 * d - 3) = (x + d - 3) + d * 2 by lia,
        Nat.mod_eq_of_lt (show (x + d - 3) + d * 2 < 3 * d by lia)]
      exact divmod_eq (by lia)
    · rw [show x + d * 1 + (3 * d - 3) = (x + d - 3 + d * 0) + 3 * d * 1 by lia,
        mod_three_mul (by lia)]
      exact divmod_eq (by lia)
    · rw [show x + d * 2 + (3 * d - 3) = (x + d - 3 + d * 1) + 3 * d * 1 by lia,
        mod_three_mul (by lia)]
      exact divmod_eq (by lia)
  · rw [if_neg h3, if_neg h3]
    rw [show x + d * t + (3 * d - 3) = (x - 3 + d * t) + 3 * d * 1 by lia,
      mod_three_mul (by interval_cases t <;> lia)]
    exact divmod_eq (by lia)

/-- The 4-cycle `{0, 3, d + 3, d}`. -/
def c3Set (d : ℕ) : Finset (ZMod (3 * d)) :=
  {((0 : ℕ) : ZMod (3 * d)), ((3 : ℕ) : ZMod (3 * d)), ((d : ℕ) : ZMod (3 * d)),
    ((d + 3 : ℕ) : ZMod (3 * d))}

/-- **`C_{3d}(3, d)`, third class one 4-cycle**, from a checked table. -/
def c3ColouringOf (J D : ℕ → ℕ → ℕ) {d : ℕ} (hd : 7 ≤ d)
    (hl : ∀ x t, x < d → t < 3 →
      OK4 (c3Local J D d x t) ∧ ((x ≠ 0 ∧ x ≠ 3) ∨ t = 2 → NoTwo (c3Local J D d x t))) :
    PairColouring (3 * d) (3, d) (c3Set d) := by
  classical
  have hn : NeZero (3 * d) := ⟨by lia⟩
  have hd0 : 0 < d := by lia
  have h3d : (3 : ℕ) ≠ d := by lia
  have hxt : ∀ v : ZMod (3 * d), v.val % d < d ∧ v.val / d < 3 ∧
      v.val = v.val % d + d * (v.val / d) := by
    intro v
    have hv := ZMod.val_lt v
    exact ⟨Nat.mod_lt _ hd0, by rw [Nat.div_lt_iff_lt_mul hd0]; lia,
      (Nat.mod_add_div _ _).symm⟩
  let FA : ZMod (3 * d) → Fin 3 × Bool := fun v => cc3 (J (c3Type d (v.val % d)) (v.val / d))
  let FB : ZMod (3 * d) → Fin 3 × Bool := fun v => cc3 (D (c3Type d (v.val % d)) (v.val / d))
  have hloc : ∀ v : ZMod (3 * d),
      FA v = cc3 (c3Local J D d (v.val % d) (v.val / d) 0) ∧
      FA (v - ((3 : ℕ) : ZMod (3 * d))) = cc3 (c3Local J D d (v.val % d) (v.val / d) 1) ∧
      FB v = cc3 (c3Local J D d (v.val % d) (v.val / d) 2) ∧
      FB (v - ((d : ℕ) : ZMod (3 * d))) = cc3 (c3Local J D d (v.val % d) (v.val / d) 3) := by
    intro v
    obtain ⟨hx, ht, hvx⟩ := hxt v
    refine ⟨by simp [FA, c3Local], ?_, by simp [FB, c3Local], ?_⟩
    · have hval : (v - ((3 : ℕ) : ZMod (3 * d))).val = (v.val + (3 * d - 3)) % (3 * d) :=
        val_sub_natCast v (by lia)
      have hc := coords_sub_three (by lia) hx ht
      rw [← hvx] at hc
      simp only [FA, hval]
      rw [hc.1, hc.2]
      simp [c3Local]
    · have hval : (v - ((d : ℕ) : ZMod (3 * d))).val = (v.val + (3 * d - d)) % (3 * d) :=
        val_sub_natCast v (by lia)
      have hc := coords_sub_m hd0 hx ht
      rw [← hvx] at hc
      simp only [FB, hval]
      rw [hc.1, hc.2]
      simp [c3Local]
  refine pairColouringOfQuad h3d FA FB (c3Set d) (fun w => ?_) (fun w hw2 => ?_)
  · obtain ⟨h0, h1, h2, h3⟩ := hloc w
    obtain ⟨hx, ht, -⟩ := hxt w
    rw [h0, h1, h2, h3]
    exact quad4_of_ok4 (hl _ _ hx ht).1
  · obtain ⟨h0, h1, h2, h3⟩ := hloc w
    obtain ⟨hx, ht, hvx⟩ := hxt w
    have hsmall : (w.val % d = 0 ∨ w.val % d = 3) ∧ w.val / d ≤ 1 := by
      by_contra hcon
      have hno := (hl _ _ hx ht).2 (by lia)
      rw [h0, h1, h2, h3] at hw2
      rcases hw2 with e | e | e | e <;> simp only [cc3, Fin.ext_iff] at e
      exacts [hno 0 e, hno 1 e, hno 2 e, hno 3 e]
    have hw : w = ((w.val : ℕ) : ZMod (3 * d)) := (ZMod.natCast_zmod_val w).symm
    have hcases : w.val = 0 ∨ w.val = 3 ∨ w.val = d ∨ w.val = d + 3 := by
      have : w.val / d = 0 ∨ w.val / d = 1 := by lia
      rcases this with e | e <;> rw [e] at hvx <;> lia
    rw [hw]
    simp only [c3Set, Finset.mem_insert, Finset.mem_singleton]
    rcases hcases with e | e | e | e <;> rw [e] <;> simp

/-- `C_{3d}(3, d)` for `3 ∤ d`, `d ≥ 13` odd. -/
noncomputable def c3Colouring {d : ℕ} (hd : 13 ≤ d) (hdo : Odd d) (h3 : ¬ 3 ∣ d) :
    PairColouring (3 * d) (3, d) (c3Set d) :=
  if hk : d % 6 = 1 then
    c3ColouringOf c3J1 c3D1 (by lia) (fun _ _ hx ht => c3_local1 hk hd hx ht)
  else
    c3ColouringOf c3J5 c3D5 (by lia) (fun _ _ hx ht => c3_local5 (by
      obtain ⟨q, rfl⟩ := hdo; lia) (by obtain ⟨q, rfl⟩ := hdo; lia) hx ht)

end EcdCirculants
