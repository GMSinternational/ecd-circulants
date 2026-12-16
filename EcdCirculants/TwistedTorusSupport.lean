import EcdCirculants.TwistedTorus

/-!
# The class `2` of `ttColouring` lies on at most 8 vertices

Class `2` only occurs at the vertices with (column, row) `(d - 2, L - 3)`, `(d - 2, L - 2)`,
`(d - 1, L - 3)`, `(d - 1, L - 2)`, `(d - 1, L - 1)`, and in column `0` at the rows `r + c` with
`r ∈ {L - 3, L - 2, L - 1}`.  A vertex is determined by its column and row.
-/

namespace EcdCirculants

/-- Where class `2` occurs, by types. -/
lemma tt_types_two :
    (∀ p ∈ ttYP, ∀ q ∈ ttXP, (ttH q.1 p.1 / 2 % 3 = 2 ∨ ttH q.2 p.1 / 2 % 3 = 2 ∨
        ttV q.1 p.1 / 2 % 3 = 2 ∨ ttV q.1 p.2 / 2 % 3 = 2) →
        (q.1 = 3 ∧ (p.1 = 5 ∨ p.1 = 6)) ∨ (q.1 = 4 ∧ (p.1 = 5 ∨ p.1 = 6 ∨ p.1 = 7))) ∧
    (∀ p ∈ ttYP, (ttH 0 p.1 / 2 % 3 = 2 ∨ ttH 4 p.1 / 2 % 3 = 2 ∨
        ttV 0 p.1 / 2 % 3 = 2 ∨ ttV 0 p.2 / 2 % 3 = 2) → p.1 = 5 ∨ p.1 = 6 ∨ p.1 = 7) := by
  decide +kernel

lemma cc3_two {k : ℕ} (h : (cc3 k).1 = 2) : k / 2 % 3 = 2 := by
  have := congrArg Fin.val h
  simpa [cc3] using this

lemma ttX_eq_three {d x : ℕ} (h : ttX d x = 3) : x = d - 2 := by
  unfold ttX at h; split_ifs at h <;> lia

lemma ttX_eq_four {d x : ℕ} (h : ttX d x = 4) : x = d - 1 := by
  unfold ttX at h; split_ifs at h <;> lia

lemma ttY_ge_five {L y : ℕ} (h : ttY L y = 5 ∨ ttY L y = 6 ∨ ttY L y = 7) :
    y = L - 3 ∨ y = L - 2 ∨ y = L - 1 := by
  unfold ttY at h; split_ifs at h <;> lia

lemma ttY_five_six {L y : ℕ} (h : ttY L y = 5 ∨ ttY L y = 6) : y = L - 3 ∨ y = L - 2 := by
  unfold ttY at h; split_ifs at h <;> lia

/-- The 8 possible (column, row) pairs of the vertices carrying class `2`. -/
def ttT (d L c : ℕ) : Finset (ℕ × ℕ) :=
  {(d - 2, L - 3), (d - 2, L - 2), (d - 1, L - 3), (d - 1, L - 2), (d - 1, L - 1),
    (0, (L - 3 + c % L) % L), (0, (L - 2 + c % L) % L), (0, (L - 1 + c % L) % L)}

lemma ttT_card (d L c : ℕ) : (ttT d L c).card ≤ 8 := by
  unfold ttT
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  exact (Finset.card_insert_le _ _).trans (by simp)

lemma tt_mem_T {d L w c : ℕ} [NeZero (d * L)] (hd : 3 ≤ d) (hdo : d % 2 = 1) (hL : 5 ≤ L)
    (hLo : L % 2 = 1) (hw : w ≤ L) (hwc : (w : ZMod L) * c = 1) (v : ZMod (d * L))
    (hv : (ttFA d L c v).1 = 2 ∨ (ttFA d L c (v - ((1 : ℕ) : ZMod (d * L)))).1 = 2 ∨
      (ttFB d L c v).1 = 2 ∨ (ttFB d L c (v - ((d * w : ℕ) : ZMod (d * L)))).1 = 2) :
    (v.val % d, (ttRow d L c v).val) ∈ ttT d L c := by
  have hL0 : NeZero L := ⟨by lia⟩
  have hd0 : 0 < d := by lia
  have hx : v.val % d < d := Nat.mod_lt _ hd0
  have hy : (ttRow d L c v).val < L := ZMod.val_lt _
  obtain ⟨hb1, hb2⟩ := ttRow_sub_b hd0 hw hwc v
  obtain ⟨hA, hB⟩ := ttRow_sub_one hd0 (by lia) c v
  by_cases hx0 : v.val % d = 0
  · obtain ⟨h1, h2⟩ := hB hx0
    set r := ttRow d L c v - c with hr
    have hr' : ttRow d L c (v - ((d * w : ℕ) : ZMod (d * L))) - c = r - 1 := by rw [hb2, hr]; ring
    have e1 : ttFA d L c v = cc3 (ttH 0 (ttY L r.val)) := by
      simp only [ttFA, hx0, ttX_zero hd, ttH_zero]
    have e2 : ttFA d L c (v - ((1 : ℕ) : ZMod (d * L))) = cc3 (ttH 4 (ttY L r.val)) := by
      simp only [ttFA, h1, ttX_last, h2, hr]
    have e3 : ttFB d L c v = cc3 (ttV 0 (ttY L r.val)) := by simp only [ttFB, hx0, if_true, hr]
    have e4 : ttFB d L c (v - ((d * w : ℕ) : ZMod (d * L))) =
        cc3 (ttV 0 (ttY L ((r.val + L - 1) % L))) := by
      simp only [ttFB, hb1, hx0, if_true, hr', val_sub_one_row]
    rw [e1, e2, e3, e4] at hv
    have ht := tt_types_two.2 (ttY L r.val, ttY L ((r.val + L - 1) % L))
      (ttY_pair hL hLo (ZMod.val_lt r))
      (by rcases hv with h | h | h | h <;> simp only [cc3_two h, true_or, or_true])
    have hrv := ttY_ge_five ht
    have hrow : (ttRow d L c v).val = (r.val + c % L) % L := by
      rw [show ttRow d L c v = r + (c : ZMod L) by rw [hr]; ring, ZMod.val_add, ZMod.val_natCast]
    rw [hx0, hrow]
    simp only [ttT, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rcases hrv with e | e | e <;> rw [e] <;> simp
  · obtain ⟨h1, h2⟩ := hA hx0
    set y := ttRow d L c v with hy'
    have e1 : ttFA d L c v = cc3 (ttH (ttX d (v.val % d)) (ttY L y.val)) := rfl
    have e2 : ttFA d L c (v - ((1 : ℕ) : ZMod (d * L))) =
        cc3 (ttH (ttX d (v.val % d - 1)) (ttY L y.val)) := by
      simp only [ttFA, h1, h2, hy']
    have e3 : ttFB d L c v = cc3 (ttV (ttX d (v.val % d)) (ttY L y.val)) := by
      simp only [ttFB, hx0, if_false, hy']
    have e4 : ttFB d L c (v - ((d * w : ℕ) : ZMod (d * L))) =
        cc3 (ttV (ttX d (v.val % d)) (ttY L ((y.val + L - 1) % L))) := by
      simp only [ttFB, hb1, hx0, if_false, hb2, hy', val_sub_one_row]
    rw [e1, e2, e3, e4] at hv
    have ht := tt_types_two.1 (ttY L y.val, ttY L ((y.val + L - 1) % L))
      (ttY_pair hL hLo hy) (ttX d (v.val % d), ttX d (v.val % d - 1)) (ttX_pair hd hdo hx hx0)
      (by rcases hv with h | h | h | h <;> simp only [cc3_two h, true_or, or_true])
    simp only [ttT, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rcases ht with ⟨hX, hY⟩ | ⟨hX, hY⟩
    · have := ttX_eq_three hX
      rcases ttY_five_six hY with e | e <;> simp [this, e]
    · have := ttX_eq_four hX
      rcases ttY_ge_five hY with e | e | e <;> simp [this, e]

/-- A vertex is determined by its column and row. -/
lemma tt_coord_inj {d L w c : ℕ} [NeZero (d * L)] (hd0 : 0 < d)
    (hwc : (w : ZMod L) * c = 1) :
    Function.Injective (fun v : ZMod (d * L) => (v.val % d, (ttRow d L c v).val)) := by
  intro v v' h
  obtain ⟨hx, hy⟩ := Prod.mk.inj h
  have hk : ∀ u : ZMod (d * L), u.val / d < L := fun u => by
    rw [Nat.div_lt_iff_lt_mul hd0]; have := ZMod.val_lt u; lia
  have hrow : ttRow d L c v = ttRow d L c v' := by
    have hL : NeZero L := ⟨fun h0 => by have := hk v; lia⟩
    exact ZMod.val_injective _ hy
  have hkk : ((v.val / d : ℕ) : ZMod L) = ((v'.val / d : ℕ) : ZMod L) := by
    have := congrArg (· * (w : ZMod L)) hrow
    simp only [ttRow, mul_assoc, mul_comm (c : ZMod L), hwc, mul_one] at this
    exact this
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hk v), Nat.mod_eq_of_lt (hk v')] at hkk
  apply ZMod.val_injective
  rw [← Nat.mod_add_div v.val d, ← Nat.mod_add_div v'.val d, hx, hkk]

/-- **The class `2` of `ttColouring` lies on at most 8 vertices.** -/
theorem ttColouring_support_card {d L w c : ℕ} [NeZero (d * L)] (hd : 3 ≤ d) (hdo : d % 2 = 1)
    (hL : 5 ≤ L) (hLo : L % 2 = 1) (hw : w ≤ L) (hwc : (w : ZMod L) * c = 1) :
    (Finset.univ.filter fun v : ZMod (d * L) => (ttFA d L c v).1 = 2 ∨
        (ttFA d L c (v - ((1 : ℕ) : ZMod (d * L)))).1 = 2 ∨ (ttFB d L c v).1 = 2 ∨
        (ttFB d L c (v - ((d * w : ℕ) : ZMod (d * L)))).1 = 2).card ≤ 8 := by
  refine (Finset.card_le_card_of_injOn (fun v : ZMod (d * L) => (v.val % d, (ttRow d L c v).val))
    (t := ttT d L c) ?_ ((tt_coord_inj (by lia) hwc).injOn)).trans (ttT_card d L c)
  intro v hv
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
    Finset.mem_coe] at hv ⊢
  exact tt_mem_T hd hdo hL hLo hw hwc v hv

end EcdCirculants
