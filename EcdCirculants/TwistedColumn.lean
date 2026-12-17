import EcdCirculants.TwistedTorusSupport

/-!
# Class `2` of `ttColouring` per column

Each column (residue class mod `d`) carries at most `3` vertices of class `2`.
-/

namespace EcdCirculants

/-- At most 3 rows per column in `ttT`. -/
def ttT3 (d L c x : ℕ) : Finset ℕ :=
  if x = d - 2 then {L - 3, L - 2}
  else if x = d - 1 then {L - 3, L - 2, L - 1}
  else {(L - 3 + c % L) % L, (L - 2 + c % L) % L, (L - 1 + c % L) % L}

lemma ttT3_card (d L c x : ℕ) : (ttT3 d L c x).card ≤ 3 := by
  unfold ttT3
  split_ifs
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))
  · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))

lemma ttT_col {d L c x y : ℕ} (hd : 3 ≤ d) (h : (x, y) ∈ ttT d L c) : y ∈ ttT3 d L c x := by
  simp only [ttT, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  unfold ttT3
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp
  · simp
  · rw [if_neg (by lia), if_pos rfl]; simp
  · rw [if_neg (by lia), if_pos rfl]; simp
  · rw [if_neg (by lia), if_pos rfl]; simp
  · rw [if_neg (by lia), if_neg (by lia)]; simp
  · rw [if_neg (by lia), if_neg (by lia)]; simp
  · rw [if_neg (by lia), if_neg (by lia)]; simp

/-- **At most 3 vertices of class `2` per column.** -/
theorem ttColouring_col_card {d L w c : ℕ} [NeZero (d * L)] (hd : 3 ≤ d) (hdo : d % 2 = 1)
    (hL : 5 ≤ L) (hLo : L % 2 = 1) (hw : w ≤ L) (hwc : (w : ZMod L) * c = 1) (x : ℕ) :
    ((Finset.univ.filter fun v : ZMod (d * L) => (ttFA d L c v).1 = 2 ∨
        (ttFA d L c (v - ((1 : ℕ) : ZMod (d * L)))).1 = 2 ∨ (ttFB d L c v).1 = 2 ∨
        (ttFB d L c (v - ((d * w : ℕ) : ZMod (d * L)))).1 = 2).filter
        fun v => v.val % d = x).card ≤ 3 := by
  refine (Finset.card_le_card_of_injOn (fun v : ZMod (d * L) => (ttRow d L c v).val)
    (t := ttT3 d L c x) ?_ ?_).trans (ttT3_card d L c x)
  · intro v hv
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    have := tt_mem_T hd hdo hL hLo hw hwc v hv.1
    rw [hv.2] at this
    exact ttT_col hd this
  · intro v hv v' hv' h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv hv'
    refine tt_coord_inj (by lia) hwc ?_
    simp only at h ⊢
    rw [hv.2, hv'.2, h]

/-- Multiplication by a unit `a` permutes the columns. -/
lemma col_mul_eq {d L a : ℕ} [NeZero (d * L)] (hcop : Nat.Coprime a (d * L))
    (v v' : ZMod (d * L))
    (h : ((a : ZMod (d * L)) * v).val % d = ((a : ZMod (d * L)) * v').val % d) :
    v.val % d = v'.val % d := by
  have hdv : d ∣ d * L := Dvd.intro L rfl
  have e : ∀ u : ZMod (d * L), ((a : ZMod (d * L)) * u).val % d = (a * u.val) % d := by
    intro u
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hdv, Nat.mul_mod,
      Nat.mod_mod_of_dvd _ hdv, ← Nat.mul_mod]
  rw [e, e] at h
  have hc : Nat.gcd d a = 1 := Nat.Coprime.symm (Nat.Coprime.coprime_dvd_right hdv hcop)
  exact Nat.ModEq.cancel_left_of_coprime hc h

/-- **After multiplication by a unit, still at most 3 vertices of class `2` per column.** -/
theorem ttColouring_mul_col_card {d L w c a : ℕ} [NeZero (d * L)] (hd : 3 ≤ d)
    (hdo : d % 2 = 1) (hL : 5 ≤ L) (hLo : L % 2 = 1) (hw : w ≤ L) (hwc : (w : ZMod L) * c = 1)
    (hcop : Nat.Coprime a (d * L)) (i : ℕ) :
    (((Finset.univ.filter fun v : ZMod (d * L) => (ttFA d L c v).1 = 2 ∨
        (ttFA d L c (v - ((1 : ℕ) : ZMod (d * L)))).1 = 2 ∨ (ttFB d L c v).1 = 2 ∨
        (ttFB d L c (v - ((d * w : ℕ) : ZMod (d * L)))).1 = 2).image
        fun x => (a : ZMod (d * L)) * x).filter fun v => v.val % d = i).card ≤ 3 := by
  classical
  rw [Finset.filter_image]
  refine Finset.card_image_le.trans ?_
  set S := (Finset.univ.filter fun v : ZMod (d * L) => (ttFA d L c v).1 = 2 ∨
        (ttFA d L c (v - ((1 : ℕ) : ZMod (d * L)))).1 = 2 ∨ (ttFB d L c v).1 = 2 ∨
        (ttFB d L c (v - ((d * w : ℕ) : ZMod (d * L)))).1 = 2) with hS
  by_cases hne : (S.filter fun v => ((a : ZMod (d * L)) * v).val % d = i).Nonempty
  · obtain ⟨v0, hv0⟩ := hne
    refine (Finset.card_le_card ?_).trans
      (ttColouring_col_card hd hdo hL hLo hw hwc (v0.val % d))
    intro v hv
    rw [Finset.mem_filter] at hv hv0 ⊢
    exact ⟨hv.1, col_mul_eq hcop v v0 (hv.2.trans hv0.2.symm)⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

end EcdCirculants
