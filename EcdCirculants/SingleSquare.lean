import EcdCirculants.TwistedTorus
import EcdCirculants.Lift

/-!
# A colouring of every twisted torus whose class 2 is one square

Let `d, L ≥ 3` be odd.  The twisted torus has the points `(x, y)`, `0 ≤ x < d`, `y ∈ ℤ_L`; the
horizontal edge goes from `(x, y)` to `(x + 1, y)`, and from `(d - 1, y)` to `(0, y + s)`; the
vertical edge goes from `(x, y)` to `(x, y + 1)`.  For every even `s < L` we give a local
3-colouring in which class 2 is the square on columns `0, 1` and rows `0, 1`.  The colours depend
only on the type of the column (`0`, `1`, even, odd) and the type of the row.

Row types for `s > 0`: `0` (`y = 0`), `1` (`y = 1`), `2`, `3` (even, odd, `2 ≤ y < s`),
`4` (`y = s`), `5`, `6` (odd, even, `y > s`).  Row types for `s = 0`: `7`, `8` (`y = 0, 1`),
`9`, `10` (even, odd, `y ≥ 2`).  A colour `k` stands for class `k / 2` and bit `k % 2`.
-/

namespace EcdCirculants

/-- Row type. -/
def sgRow (s y : ℕ) : ℕ :=
  if s = 0 then (if y = 0 then 7 else if y = 1 then 8 else 9 + y % 2)
  else if y = 0 then 0 else if y = 1 then 1 else if y < s then 2 + y % 2
  else if y = s then 4 else if y % 2 = 1 then 5 else 6

/-- Column type. -/
def sgCol (x : ℕ) : ℕ := if x = 0 then 0 else if x = 1 then 1 else 2 + x % 2

/-- Colours of the horizontal edges of columns `0, 1, 2` and of the vertical edges of columns
`0, 1, 2`, by row type. -/
def sgTab : List (List ℕ) :=
  [[5, 0, 3, 4, 4, 1], [5, 2, 0, 0, 3, 3], [2, 0, 1, 3, 1, 2], [2, 0, 1, 0, 3, 3],
   [2, 0, 1, 1, 1, 2], [2, 3, 1, 3, 0, 0], [2, 3, 1, 0, 1, 2],
   [5, 1, 2, 4, 4, 0], [5, 2, 3, 2, 3, 1], [1, 2, 0, 3, 0, 3], [1, 2, 0, 2, 3, 1]]

/-- Horizontal colour by column type and row type; odd columns `x ≥ 3` repeat column `1`. -/
def sgH (X r : ℕ) : ℕ := (sgTab.getD r []).getD (if X = 3 then 1 else X) 0

/-- Vertical colour by column type and row type; columns `x ≥ 2` agree. -/
def sgV (X r : ℕ) : ℕ := (sgTab.getD r []).getD (3 + min X 2) 0

/-- Possible (row type of `y`, row type of `y - 1`, colour arriving at `(0, y)`). -/
def sgRP : List (ℕ × ℕ × ℕ) :=
  [(0, 4, 0), (0, 6, 1), (1, 0, 1), (2, 1, 1), (2, 3, 1), (3, 2, 1), (4, 1, 3), (4, 3, 3),
   (5, 4, 0), (5, 6, 1), (6, 5, 1), (7, 9, 2), (8, 7, 3), (9, 8, 0), (9, 10, 0), (10, 9, 0)]

/-- Possible (column type, type of the previous column), columns `x ≥ 1`. -/
def sgXP : List (ℕ × ℕ) := [(1, 0), (2, 1), (3, 2), (2, 3)]

/-- Class 2 occurs among four colours. -/
def Has2 (a b c e : ℕ) : Prop := a / 2 % 3 = 2 ∨ b / 2 % 3 = 2 ∨ c / 2 % 3 = 2 ∨ e / 2 % 3 = 2

instance (a b c e : ℕ) : Decidable (Has2 a b c e) := by unfold Has2; infer_instance

lemma sg_types_ok :
    (∀ p ∈ sgRP, ∀ q ∈ sgXP,
      OK4 ![sgH q.1 p.1, sgH q.2 p.1, sgV q.1 p.1, sgV q.1 p.2.1] ∧
      (Has2 (sgH q.1 p.1) (sgH q.2 p.1) (sgV q.1 p.1) (sgV q.1 p.2.1) →
        q.1 = 1 ∧ (p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 7 ∨ p.1 = 8))) := by
  decide +kernel

lemma sg_types_ok0 :
    (∀ p ∈ sgRP, OK4 ![sgH 0 p.1, p.2.2, sgV 0 p.1, sgV 0 p.2.1] ∧
      (Has2 (sgH 0 p.1) p.2.2 (sgV 0 p.1) (sgV 0 p.2.1) →
        (p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 7 ∨ p.1 = 8))) := by
  decide +kernel

/-- The horizontal colour of column type `2` by the row. -/
lemma sgH_two (s u : ℕ) : sgH 2 (sgRow s u) =
    if s = 0 then (if u = 0 then 2 else if u = 1 then 3 else 0)
    else (if u = 0 then 3 else if u = 1 then 0 else 1) := by
  unfold sgRow
  have h2 : u % 2 = 0 ∨ u % 2 = 1 := by lia
  rcases h2 with h2 | h2 <;> rw [h2] <;> split_ifs <;> first | rfl | lia

lemma sg_row_mem {L s y : ℕ} (hL : 3 ≤ L) (hLo : L % 2 = 1) (hs : s < L) (hse : s % 2 = 0)
    (hy : y < L) :
    (sgRow s y, sgRow s (if y = 0 then L - 1 else y - 1),
      sgH 2 (sgRow s (if y < s then y + L - s else y - s))) ∈ sgRP := by
  have K : ∀ r r' h : ℕ, sgRow s y = r → sgRow s (if y = 0 then L - 1 else y - 1) = r' →
      (∀ u, u = (if y < s then y + L - s else y - s) →
        (if s = 0 then (if u = 0 then 2 else if u = 1 then 3 else 0)
          else (if u = 0 then 3 else if u = 1 then 0 else 1)) = h) → (r, r', h) ∈ sgRP →
      (sgRow s y, sgRow s (if y = 0 then L - 1 else y - 1),
        sgH 2 (sgRow s (if y < s then y + L - s else y - s))) ∈ sgRP := by
    intro r r' h e1 e2 e3 hm
    rw [e1, e2, sgH_two, e3 _ rfl]; exact hm
  by_cases hs0 : s = 0
  · subst hs0
    by_cases y0 : y = 0
    · subst y0
      exact K 7 9 2 rfl (by simp only [sgRow, if_true]; split_ifs <;> lia)
        (by intro u hu; simp at hu; simp [hu]) (by decide)
    by_cases y1 : y = 1
    · subst y1
      exact K 8 7 3 rfl rfl (by intro u hu; simp at hu; simp [hu]) (by decide)
    have hu : ∀ u, u = (if y < 0 then y + L - 0 else y - 0) →
        (if 0 = 0 then (if u = 0 then 2 else if u = 1 then 3 else 0)
          else (if u = 0 then 3 else if u = 1 then 0 else 1)) = 0 := by
      intro u hu; simp at hu; simp [hu, y0, y1]
    by_cases y2 : y = 2
    · subst y2; exact K 9 8 0 rfl rfl hu (by decide)
    rcases (show y % 2 = 0 ∨ y % 2 = 1 by lia) with h | h
    · exact K 9 10 0 (by simp only [sgRow, if_true]; split_ifs <;> lia)
        (by simp only [sgRow, if_true, if_neg y0]; split_ifs <;> lia) hu (by decide)
    · exact K 10 9 0 (by simp only [sgRow, if_true]; split_ifs <;> lia)
        (by simp only [sgRow, if_true, if_neg y0]; split_ifs <;> lia) hu (by decide)
  · by_cases y0 : y = 0
    · subst y0
      by_cases hl : s = L - 1
      · exact K 0 4 0 (by simp only [sgRow, if_neg hs0, if_true])
          (by simp only [sgRow, if_neg hs0, if_true]; split_ifs <;> lia)
          (by intro u hu; split_ifs at hu ⊢ <;> lia) (by decide)
      · exact K 0 6 1 (by simp only [sgRow, if_neg hs0, if_true])
          (by simp only [sgRow, if_neg hs0, if_true]; split_ifs <;> lia)
          (by intro u hu; split_ifs at hu ⊢ <;> lia) (by decide)
    by_cases y1 : y = 1
    · subst y1
      exact K 1 0 1 (by simp [sgRow, hs0]) (by simp [sgRow, hs0])
        (by intro u hu; split_ifs at hu ⊢ <;> lia) (by decide)
    by_cases h1 : y < s
    · have hu : ∀ u, u = (if y < s then y + L - s else y - s) →
          (if s = 0 then (if u = 0 then 2 else if u = 1 then 3 else 0)
            else (if u = 0 then 3 else if u = 1 then 0 else 1)) = 1 := by
        intro u hu; rw [if_pos h1] at hu; split_ifs <;> lia
      by_cases y2 : y = 2
      · subst y2
        exact K 2 1 1 (by simp [sgRow, hs0, h1]) (by simp [sgRow, hs0]) hu (by decide)
      rcases (show y % 2 = 0 ∨ y % 2 = 1 by lia) with h | h
      · exact K 2 3 1 (by simp only [sgRow, if_neg hs0]; split_ifs <;> lia)
          (by simp only [sgRow, if_neg hs0, if_neg y0]; split_ifs <;> lia) hu (by decide)
      · exact K 3 2 1 (by simp only [sgRow, if_neg hs0]; split_ifs <;> lia)
          (by simp only [sgRow, if_neg hs0, if_neg y0]; split_ifs <;> lia) hu (by decide)
    by_cases h2 : y = s
    · have hu : ∀ u, u = (if y < s then y + L - s else y - s) →
          (if s = 0 then (if u = 0 then 2 else if u = 1 then 3 else 0)
            else (if u = 0 then 3 else if u = 1 then 0 else 1)) = 3 := by
        intro u hu; rw [if_neg h1] at hu; split_ifs <;> lia
      by_cases y2 : y = 2
      · exact K 4 1 3 (by simp only [sgRow, if_neg hs0]; split_ifs <;> lia)
          (by simp only [sgRow, if_neg hs0, if_neg y0]; split_ifs <;> lia) hu (by decide)
      · exact K 4 3 3 (by simp only [sgRow, if_neg hs0]; split_ifs <;> lia)
          (by simp only [sgRow, if_neg hs0, if_neg y0]; split_ifs <;> lia) hu (by decide)
    by_cases h3 : y = s + 1
    · exact K 5 4 0 (by simp only [sgRow, if_neg hs0]; split_ifs <;> lia)
        (by simp only [sgRow, if_neg hs0, if_neg y0]; split_ifs <;> lia)
        (by intro u hu; rw [if_neg h1] at hu; split_ifs <;> lia) (by decide)
    have hu : ∀ u, u = (if y < s then y + L - s else y - s) →
        (if s = 0 then (if u = 0 then 2 else if u = 1 then 3 else 0)
          else (if u = 0 then 3 else if u = 1 then 0 else 1)) = 1 := by
      intro u hu; rw [if_neg h1] at hu; split_ifs <;> lia
    rcases (show y % 2 = 0 ∨ y % 2 = 1 by lia) with h | h
    · exact K 6 5 1 (by simp only [sgRow, if_neg hs0]; split_ifs <;> lia)
        (by simp only [sgRow, if_neg hs0, if_neg y0]; split_ifs <;> lia) hu (by decide)
    · exact K 5 6 1 (by simp only [sgRow, if_neg hs0]; split_ifs <;> lia)
        (by simp only [sgRow, if_neg hs0, if_neg y0]; split_ifs <;> lia) hu (by decide)

lemma sg_col_mem {x : ℕ} (hx : x ≠ 0) : (sgCol x, sgCol (x - 1)) ∈ sgXP := by
  unfold sgCol sgXP
  have h2 : x % 2 = 0 ∨ x % 2 = 1 := by lia
  have h3 : (x - 1) % 2 = 1 - x % 2 := by lia
  rw [h3]
  rcases h2 with h2 | h2 <;> rw [h2] <;> split_ifs <;> simp <;> lia

lemma sg_row_small {s y : ℕ} (h : sgRow s y = 0 ∨ sgRow s y = 1 ∨ sgRow s y = 7 ∨ sgRow s y = 8) :
    y < 2 := by
  unfold sgRow at h
  split_ifs at h <;> lia

section colouring

variable {k d L s a b : ℕ}

/-- Forward colour of the first jump at a point with coordinates `X, Y`. -/
def sgFA (s : ℕ) (X : ZMod k → ℕ) (Y : ZMod k → ZMod L) (v : ZMod k) : Fin 3 × Bool :=
  cc3 (sgH (sgCol (X v)) (sgRow s (Y v).val))

/-- Forward colour of the second jump at a point with coordinates `X, Y`. -/
def sgFB (s : ℕ) (X : ZMod k → ℕ) (Y : ZMod k → ZMod L) (v : ZMod k) : Fin 3 × Bool :=
  cc3 (sgV (sgCol (X v)) (sgRow s (Y v).val))

lemma val_sub_natCast_row [NeZero L] (y : ZMod L) (hs : s < L) :
    (y - (s : ZMod L)).val = if y.val < s then y.val + L - s else y.val - s := by
  have hy := ZMod.val_lt y
  have := val_sub_natCast y hs.le
  rw [this]
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (by lia)]; lia
  · rw [show y.val + (L - s) = (y.val - s) + L by lia, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by lia)]

/-- **One square on a twisted torus.** Let the points of `ℤ_k` have columns `X < d` and rows
`Y ∈ ℤ_L` (`d, L ≥ 3` odd) such that subtracting `b` lowers the row by 1, and subtracting `a`
lowers the column by 1, or goes from column `0` to column `d - 1` and lowers the row by the even
number `s < L`. Then `C_k(a, b)` has a local 3-colouring with class 2 on columns `0, 1` and rows
`0, 1`. -/
def sgColouring [NeZero k] [NeZero L] (hab : a ≠ b) (hd : 3 ≤ d) (hdo : d % 2 = 1) (hL : 3 ≤ L)
    (hLo : L % 2 = 1) (hs : s < L) (hse : s % 2 = 0) (X : ZMod k → ℕ) (Y : ZMod k → ZMod L)
    (hb : ∀ v, X (v - (b : ℕ)) = X v ∧ Y (v - (b : ℕ)) = Y v - 1)
    (ha : ∀ v, X v ≠ 0 → X (v - (a : ℕ)) = X v - 1 ∧ Y (v - (a : ℕ)) = Y v)
    (ha0 : ∀ v, X v = 0 → X (v - (a : ℕ)) = d - 1 ∧ Y (v - (a : ℕ)) = Y v - (s : ZMod L)) :
    PairColouring k (a, b) (Finset.univ.filter fun v => X v < 2 ∧ (Y v).val < 2) := by
  have main : ∀ v, Quad4 (q4 (sgFA s X Y v) (sgFA s X Y (v - (a : ℕ))) (sgFB s X Y v)
      (sgFB s X Y (v - (b : ℕ)))) ∧ ((sgFA s X Y v).1 = 2 ∨ (sgFA s X Y (v - (a : ℕ))).1 = 2 ∨
      (sgFB s X Y v).1 = 2 ∨ (sgFB s X Y (v - (b : ℕ))).1 = 2 → X v < 2 ∧ (Y v).val < 2) := by
    intro v
    have hy := ZMod.val_lt (Y v)
    have hrow := sg_row_mem hL hLo hs hse hy
    have hprev : (Y v - 1).val = if (Y v).val = 0 then L - 1 else (Y v).val - 1 := by
      have := val_sub_natCast_row (s := 1) (Y v) (by lia)
      rw [Nat.cast_one] at this
      rw [this]; split_ifs <;> lia
    have cls : ∀ c : ℕ, (cc3 c).1 = 2 ↔ c / 2 % 3 = 2 := fun c => by
      simp only [cc3, Fin.ext_iff]; rfl
    have e4 : sgFB s X Y (v - (b : ℕ)) = cc3 (sgV (sgCol (X v))
        (sgRow s (if (Y v).val = 0 then L - 1 else (Y v).val - 1))) := by
      simp only [sgFB, (hb v).1, (hb v).2, hprev]
    by_cases h0 : X v = 0
    · have hc : sgCol (d - 1) = 2 := by unfold sgCol; split_ifs <;> lia
      have e2 : sgFA s X Y (v - (a : ℕ)) = cc3 (sgH 2
          (sgRow s (if (Y v).val < s then (Y v).val + L - s else (Y v).val - s))) := by
        simp only [sgFA, (ha0 v h0).1, (ha0 v h0).2, val_sub_natCast_row (Y v) hs, hc]
      have hc0 : sgCol (X v) = 0 := by rw [h0]; rfl
      obtain ⟨h1, h2⟩ := sg_types_ok0 _ hrow
      rw [e2, e4]
      simp only [sgFA, sgFB, hc0]
      refine ⟨by simpa using quad4_of_ok4 h1, fun h => ⟨by lia, sg_row_small (s := s) (h2 ?_)⟩⟩
      unfold Has2; simpa only [cls] using h
    · have e2 : sgFA s X Y (v - (a : ℕ)) = cc3 (sgH (sgCol (X v - 1)) (sgRow s (Y v).val)) := by
        simp only [sgFA, (ha v h0).1, (ha v h0).2]
      obtain ⟨h1, h2⟩ := sg_types_ok _ hrow _ (sg_col_mem h0)
      rw [e2, e4]
      simp only [sgFA, sgFB]
      refine ⟨by simpa using quad4_of_ok4 h1, fun h => ?_⟩
      obtain ⟨h3, h4⟩ := h2 (by unfold Has2; simpa only [cls] using h)
      refine ⟨?_, sg_row_small h4⟩
      simp only [sgCol] at h3
      split_ifs at h3 <;> lia
  exact pairColouringOfQuad hab (sgFA s X Y) (sgFB s X Y) _ (fun v => (main v).1)
    (fun v h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (main v).2 h⟩)

end colouring

end EcdCirculants
