import EcdCirculants.ThreeSquare

/-!
# vexpaer's colouring of the twisted torus (Case 2a), type level

The twisted torus `T(d, L; c)` has vertices `(x, y)`, `0 ≤ x < d`, `y ∈ ℤ_L`; the horizontal edge
goes from `(x, y)` to `(x + 1, y)` for `x < d - 1` and from `(d - 1, y)` to `(0, y + c)`, the
vertical edge from `(x, y)` to `(x, y + 1)`.  For odd `d ≥ 3` and odd `L ≥ 5`, X. Wang
(vexpaer/justsomepaper, `papers/diko-mazak-circulant-ecd`, Case 2a) gives a local 3-colouring whose
class `2` is an 8-cycle.  We restate it by column types `ttX` and row types `ttY`
(column `0` is read in the shifted row `r = y - c`), and check the local condition on all pairs of
neighbouring types.  A colour `k` stands for class `k / 2` and bit `k % 2`, as in `ThreeSquare.lean`.

Column types: `0` (`x = 0`), `1` (odd, `1 ≤ x ≤ d - 3`), `2` (even, `2 ≤ x ≤ d - 3`),
`3` (`x = d - 2`), `4` (`x = d - 1`).
Row types: `0` (`y = 0`), `1` (`y = 1`), `2` (even, `2 ≤ y ≤ L - 4`), `3` (odd, `3 ≤ y ≤ L - 4`),
`5` (`L - 3`), `6` (`L - 2`), `7` (`L - 1`).
-/

namespace EcdCirculants

/-- Column type. -/
def ttX (d x : ℕ) : ℕ :=
  if x = d - 1 then 4 else if x = d - 2 then 3 else if x = 0 then 0 else if x % 2 = 1 then 1 else 2

/-- Row type. -/
def ttY (L y : ℕ) : ℕ :=
  if y = L - 1 then 7 else if y = L - 2 then 6 else if y = L - 3 then 5 else if y = 0 then 0
  else if y = 1 then 1 else if y % 2 = 0 then 2 else 3

/-- Horizontal (forward) colour by column and row type. -/
def ttH : ℕ → ℕ → ℕ
  | 1, 0 => 2 | 1, 1 => 3 | 1, _ => 1
  | 3, 0 => 1 | 3, 5 => 5 | 3, 6 => 5 | 3, 7 => 3 | 3, _ => 2
  | 4, 5 => 4 | 4, 6 => 1 | 4, 7 => 5 | 4, _ => 3
  | _, _ => 0

/-- Vertical (forward) colour by column and row type (for column `0`, the type of `r = y - c`). -/
def ttV : ℕ → ℕ → ℕ
  | 0, 5 => 5 | 0, 6 => 4 | 0, 7 => 1 | 0, 0 => 2 | 0, 2 => 2 | 0, _ => 1
  | 1, 0 => 1 | 1, 1 => 2 | 1, 3 => 2 | 1, 6 => 2 | 1, _ => 3
  | 2, 0 => 1 | 2, 1 => 2 | 2, 3 => 2 | 2, 6 => 2 | 2, _ => 3
  | 3, 5 => 4 | 3, 7 => 2 | 3, 0 => 3 | 3, 2 => 3 | 3, _ => 1
  | _, 6 => 4 | _, 7 => 2 | _, 1 => 1 | _, 3 => 1 | _, _ => 0

/-- Possible (row type, type of the previous row). -/
def ttYP : List (ℕ × ℕ) := [(0, 7), (1, 0), (2, 1), (2, 3), (3, 2), (5, 3), (5, 1), (6, 5), (7, 6)]

/-- Possible (column type, type of the previous column), columns `x ≥ 1`. -/
def ttXP : List (ℕ × ℕ) := [(1, 0), (2, 1), (1, 2), (3, 2), (3, 0), (4, 3)]

/-- The local condition on all pairs of neighbouring types. -/
lemma tt_types_ok :
    (∀ p ∈ ttYP, ∀ q ∈ ttXP, OK4 ![ttH q.1 p.1, ttH q.2 p.1, ttV q.1 p.1, ttV q.1 p.2]) ∧
    (∀ p ∈ ttYP, OK4 ![ttH 0 p.1, ttH 4 p.1, ttV 0 p.1, ttV 0 p.2]) := by
  decide +kernel

lemma ttY_pair {L y : ℕ} (hL : 5 ≤ L) (hLo : L % 2 = 1) (hy : y < L) :
    (ttY L y, ttY L ((y + L - 1) % L)) ∈ ttYP := by
  have hprev : (y + L - 1) % L = if y = 0 then L - 1 else y - 1 := by
    split_ifs with h
    · subst h; rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by lia)
    · rw [show y + L - 1 = (y - 1) + L by lia, Nat.add_mod_right, Nat.mod_eq_of_lt (by lia)]
  rw [hprev]
  unfold ttY ttYP
  split_ifs <;> simp <;> lia

lemma ttX_pair {d x : ℕ} (hd : 3 ≤ d) (hdo : d % 2 = 1) (hx : x < d) (hx0 : x ≠ 0) :
    (ttX d x, ttX d (x - 1)) ∈ ttXP := by
  unfold ttX ttXP
  split_ifs <;> simp <;> lia

lemma ttX_last (d : ℕ) : ttX d (d - 1) = 4 := by
  unfold ttX; simp

lemma ttX_zero {d : ℕ} (hd : 3 ≤ d) : ttX d 0 = 0 := by
  unfold ttX; split_ifs <;> lia

/-! ### Coordinates on `C_{dL}(1, d w)`

The vertex `v` of `ℤ_{dL}` has column `v mod d` and level `k = v div d`; with `c w ≡ 1 (mod L)`
its row is `y = k c` in `ℤ_L`.  Jump `1` moves along the row (and at column `d - 1` to column `0`,
level `k + 1`, row `y + c`); jump `d w` moves the level by `w`, the row by `1`. -/

lemma tt_sub_b {d L w v : ℕ} (hd : 0 < d) :
    (v + (d * L - d * w)) % (d * L) % d = v % d ∧
      (v + (d * L - d * w)) % (d * L) / d = (v / d + (L - w)) % L := by
  have hv' : v = v % d + d * (v / d) := (Nat.mod_add_div v d).symm
  have hm : v + (d * L - d * w) = v % d + d * (v / d + (L - w)) := by
    rw [Nat.mul_add, Nat.mul_sub]; lia
  have hx : v % d < d := Nat.mod_lt _ hd
  refine ⟨?_, ?_⟩
  · rw [Nat.mod_mul_right_mod, hm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  · rw [Nat.mod_mul_right_div_self, hm, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hx,
      Nat.zero_add]

lemma tt_sub_one {d L v : ℕ} (hd : 0 < d) (hL : 0 < L) (hv : v < d * L) :
    (v % d ≠ 0 → (v + (d * L - 1)) % (d * L) % d = v % d - 1 ∧
        (v + (d * L - 1)) % (d * L) / d = v / d) ∧
      (v % d = 0 → (v + (d * L - 1)) % (d * L) % d = d - 1 ∧
        (v + (d * L - 1)) % (d * L) / d = (v / d + (L - 1)) % L) := by
  have hv' : v = v % d + d * (v / d) := (Nat.mod_add_div v d).symm
  have hk : v / d < L := by rw [Nat.div_lt_iff_lt_mul hd]; lia
  have hx : v % d < d := Nat.mod_lt _ hd
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · have hm : v + (d * L - 1) = (v % d - 1) + d * (v / d + L) := by
      rw [Nat.mul_add]; have := Nat.one_le_iff_ne_zero.mpr h0; lia
    have hx1 : v % d - 1 < d := by lia
    refine ⟨?_, ?_⟩
    · rw [Nat.mod_mul_right_mod, hm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx1]
    · rw [Nat.mod_mul_right_div_self, hm, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hx1,
        Nat.zero_add, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · have hm : v + (d * L - 1) = (d - 1) + d * (v / d + (L - 1)) := by
      rw [Nat.mul_add, Nat.mul_sub, Nat.mul_one]; have : d ≤ d * L := Nat.le_mul_of_pos_right _ hL
      lia
    have hx1 : d - 1 < d := by lia
    refine ⟨?_, ?_⟩
    · rw [Nat.mod_mul_right_mod, hm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx1]
    · rw [Nat.mod_mul_right_div_self, hm, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hx1,
        Nat.zero_add]

/-- The row of a vertex of `ℤ_{dL}`: `(v div d) · c` in `ℤ_L`. -/
def ttRow (d L c : ℕ) (v : ZMod (d * L)) : ZMod L := ((v.val / d : ℕ) : ZMod L) * c

section rows

variable {d L : ℕ} [NeZero (d * L)]

lemma ttRow_sub_b (hd : 0 < d) {w c : ℕ} (hw : w ≤ L) (hwc : (w : ZMod L) * c = 1)
    (v : ZMod (d * L)) :
    (v - ((d * w : ℕ) : ZMod (d * L))).val % d = v.val % d ∧
      ttRow d L c (v - ((d * w : ℕ) : ZMod (d * L))) = ttRow d L c v - 1 := by
  have hval := val_sub_natCast v (show d * w ≤ d * L from Nat.mul_le_mul_left _ hw)
  obtain ⟨h1, h2⟩ := tt_sub_b (L := L) (w := w) (v := v.val) hd
  refine ⟨by rw [hval, h1], ?_⟩
  unfold ttRow
  rw [hval, h2, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hw, ZMod.natCast_self, add_mul,
    sub_mul, hwc]
  ring

lemma ttRow_sub_one (hd : 0 < d) (hL : 0 < L) (c : ℕ) (v : ZMod (d * L)) :
    (v.val % d ≠ 0 → (v - ((1 : ℕ) : ZMod (d * L))).val % d = v.val % d - 1 ∧
        ttRow d L c (v - ((1 : ℕ) : ZMod (d * L))) = ttRow d L c v) ∧
      (v.val % d = 0 → (v - ((1 : ℕ) : ZMod (d * L))).val % d = d - 1 ∧
        ttRow d L c (v - ((1 : ℕ) : ZMod (d * L))) = ttRow d L c v - c) := by
  have hn : 1 ≤ d * L := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hval := val_sub_natCast v hn
  obtain ⟨hA, hB⟩ := tt_sub_one (v := v.val) hd hL (ZMod.val_lt v)
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · obtain ⟨h1, h2⟩ := hA h0
    exact ⟨by rw [hval, h1], by unfold ttRow; rw [hval, h2]⟩
  · obtain ⟨h1, h2⟩ := hB h0
    refine ⟨by rw [hval, h1], ?_⟩
    unfold ttRow
    rw [hval, h2, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (by lia), ZMod.natCast_self]
    push_cast; ring

end rows

lemma ttH_zero (y : ℕ) : ttH 0 y = 0 := by
  rcases y with _ | _ | _ | _ | _ | _ | _ | _ | y <;> rfl

lemma val_sub_one_row {L : ℕ} [NeZero L] (y : ZMod L) :
    (y - 1).val = (y.val + L - 1) % L := by
  have hL : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have := val_sub_natCast y hL
  rw [Nat.cast_one] at this
  rw [this, Nat.add_sub_assoc hL]

/-- Forward jump-`1` colour. -/
def ttFA (d L c : ℕ) (v : ZMod (d * L)) : Fin 3 × Bool :=
  cc3 (ttH (ttX d (v.val % d)) (ttY L (ttRow d L c v).val))

/-- Forward jump-`d w` colour (column `0` read in the row `r = y - c`). -/
def ttFB (d L c : ℕ) (v : ZMod (d * L)) : Fin 3 × Bool :=
  cc3 (if v.val % d = 0 then ttV 0 (ttY L (ttRow d L c v - c).val)
    else ttV (ttX d (v.val % d)) (ttY L (ttRow d L c v).val))

/-- **vexpaer's Case 2a on `C_{dL}(1, d w)`** (`c w ≡ 1 mod L`), class `2` on the vertices where it
occurs (at most 8 of them, see below). -/
def ttColouring {d L w c : ℕ} [NeZero (d * L)] (hd : 3 ≤ d) (hdo : d % 2 = 1) (hL : 5 ≤ L)
    (hLo : L % 2 = 1) (hw0 : 0 < w) (hw : w ≤ L) (hwc : (w : ZMod L) * c = 1) :
    PairColouring (d * L) (1, d * w)
      (Finset.univ.filter fun v => (ttFA d L c v).1 = 2 ∨
        (ttFA d L c (v - ((1 : ℕ) : ZMod (d * L)))).1 = 2 ∨ (ttFB d L c v).1 = 2 ∨
        (ttFB d L c (v - ((d * w : ℕ) : ZMod (d * L)))).1 = 2) := by
  classical
  have hL0 : NeZero L := ⟨by lia⟩
  have hd0 : 0 < d := by lia
  have hne : (1 : ℕ) ≠ d * w := by
    have : d ≤ d * w := Nat.le_mul_of_pos_right _ hw0
    lia
  refine pairColouringOfQuad hne (ttFA d L c) (ttFB d L c) _ (fun v => ?_)
    (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
  have hx : v.val % d < d := Nat.mod_lt _ hd0
  have hy : (ttRow d L c v).val < L := ZMod.val_lt _
  obtain ⟨hb1, hb2⟩ := ttRow_sub_b hd0 hw hwc v
  obtain ⟨hA, hB⟩ := ttRow_sub_one hd0 (by lia) c v
  by_cases hx0 : v.val % d = 0
  · obtain ⟨h1, h2⟩ := hB hx0
    set r := ttRow d L c v - c with hr
    have hr' : ttRow d L c (v - ((d * w : ℕ) : ZMod (d * L))) - c = r - 1 := by rw [hb2, hr]; ring
    have hok := tt_types_ok.2 (ttY L r.val, ttY L ((r.val + L - 1) % L))
      (ttY_pair hL hLo (ZMod.val_lt r))
    have e1 : ttFA d L c v = cc3 (ttH 0 (ttY L r.val)) := by
      simp only [ttFA, hx0, ttX_zero hd, ttH_zero]
    have e2 : ttFA d L c (v - ((1 : ℕ) : ZMod (d * L))) = cc3 (ttH 4 (ttY L r.val)) := by
      simp only [ttFA, h1, ttX_last, h2, hr]
    have e3 : ttFB d L c v = cc3 (ttV 0 (ttY L r.val)) := by simp only [ttFB, hx0, if_true, hr]
    have e4 : ttFB d L c (v - ((d * w : ℕ) : ZMod (d * L))) =
        cc3 (ttV 0 (ttY L ((r.val + L - 1) % L))) := by
      simp only [ttFB, hb1, hx0, if_true, hr', val_sub_one_row]
    have := quad4_of_ok4 hok
    simpa only [e1, e2, e3, e4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] using this
  · obtain ⟨h1, h2⟩ := hA hx0
    set y := ttRow d L c v with hy'
    have hok := tt_types_ok.1 (ttY L y.val, ttY L ((y.val + L - 1) % L))
      (ttY_pair hL hLo hy) (ttX d (v.val % d), ttX d (v.val % d - 1)) (ttX_pair hd hdo hx hx0)
    have e1 : ttFA d L c v = cc3 (ttH (ttX d (v.val % d)) (ttY L y.val)) := rfl
    have e2 : ttFA d L c (v - ((1 : ℕ) : ZMod (d * L))) =
        cc3 (ttH (ttX d (v.val % d - 1)) (ttY L y.val)) := by
      simp only [ttFA, h1, h2, hy']
    have e3 : ttFB d L c v = cc3 (ttV (ttX d (v.val % d)) (ttY L y.val)) := by
      simp only [ttFB, hx0, if_false, hy']
    have e4 : ttFB d L c (v - ((d * w : ℕ) : ZMod (d * L))) =
        cc3 (ttV (ttX d (v.val % d)) (ttY L ((y.val + L - 1) % L))) := by
      simp only [ttFB, hb1, hx0, if_false, hb2, hy', val_sub_one_row]
    have := quad4_of_ok4 hok
    simpa only [e1, e2, e3, e4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] using this

end EcdCirculants
