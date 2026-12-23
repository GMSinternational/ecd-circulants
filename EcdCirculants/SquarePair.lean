import EcdCirculants.SingleSquare
import EcdCirculants.StraightMain

/-!
# Every connected 4-regular circulant of odd order has a colouring whose class 2 is one square

For odd `k ≥ 7` and a connected `C_k(a, b)` we construct a local 3-colouring with class 2 on
`{0, a, a + b, b}` (`exists_squareColouring`).  If both jumps are units this is `colourPair`.
Otherwise one jump, say `b`, has `d = gcd(k, b) ≥ 3`; with `L = k / d` the vertices are
`x a + y b`, `0 ≤ x < d`, `y ∈ ℤ_L`, and `sgColouring` applies, after replacing `a` by `-a` when
the twist is odd.  This is Lemma 1 of `docs/r2/`.
-/

namespace EcdCirculants

/-- Enlarge the set that contains the vertices of class 2. -/
def PairColouring.mono {n : ℕ} {p : ℕ × ℕ} {S T : Finset (ZMod n)} (F : PairColouring n p S)
    (h : S ⊆ T) : PairColouring n p T :=
  ⟨F.f, F.partner, F.distinct, fun w j σ hj h2 => h (F.support w j σ hj h2)⟩

section coordinates

variable {k d L a b : ℕ}

/-- `y ↦ y b` as a homomorphism `ℤ_L → ℤ_k`, when `L b = 0` in `ℤ_k`. -/
def rowHom (h : ((L * b : ℕ) : ZMod k) = 0) : ZMod L →+ ZMod k :=
  ZMod.lift L ⟨(zmultiplesHom (ZMod k)) (b : ZMod k), by
    simpa [zmultiplesHom_apply] using h⟩

lemma rowHom_natCast (h : ((L * b : ℕ) : ZMod k) = 0) (m : ℕ) :
    rowHom h (m : ZMod L) = (m : ZMod k) * b := by
  have := ZMod.lift_coe L ⟨(zmultiplesHom (ZMod k)) (b : ZMod k), by
    simpa [zmultiplesHom_apply] using h⟩ (m : ℤ)
  simpa [rowHom, zmultiplesHom_apply] using this

lemma rowHom_eq [NeZero L] (h : ((L * b : ℕ) : ZMod k) = 0) (y : ZMod L) :
    rowHom h y = (y.val : ZMod k) * b := by
  rw [← rowHom_natCast h, ZMod.natCast_zmod_val]

/-- **Coordinates.** Let `k = d L`, `gcd(k, b) = d` and `gcd(a, d) = 1`. Every `v ∈ ℤ_k` is
`X v · a + Y v · b` with `X v < d` and `Y v ∈ ℤ_L`. Subtracting `j b` lowers the row by `j`;
subtracting `a` lowers the column, or leads from column `0` to column `d - 1` and lowers the row
by the twist `s`, where `d a = s b`. -/
theorem exists_coords [NeZero k] (hk : k = d * L) (hd : 0 < d) (hL : 0 < L)
    (hdb : Nat.gcd k b = d) (hda : Nat.Coprime a d) {s : ℕ}
    (htw : (d : ZMod k) * a = (s : ZMod k) * b) :
    ∃ (X : ZMod k → ℕ) (Y : ZMod k → ZMod L), (∀ v, X v < d) ∧
      (∀ v, (X v : ZMod k) * a + ((Y v).val : ZMod k) * b = v) ∧
      (∀ v (j : ℕ), X (v - (j : ZMod k) * b) = X v ∧ Y (v - (j : ZMod k) * b) = Y v - j) ∧
      (∀ v, X v ≠ 0 → X (v - (a : ℕ)) = X v - 1 ∧ Y (v - (a : ℕ)) = Y v) ∧
      (∀ v, X v = 0 → X (v - (a : ℕ)) = d - 1 ∧ Y (v - (a : ℕ)) = Y v - (s : ZMod L)) := by
  classical
  have : NeZero L := ⟨by lia⟩
  have : NeZero d := ⟨by lia⟩
  have hdk : d ∣ k := ⟨L, hk⟩
  have hdb' : d ∣ b := hdb ▸ Nat.gcd_dvd_right k b
  obtain ⟨b₁, hb₁⟩ := hdb'
  have hLb : ((L * b : ℕ) : ZMod k) = 0 := by
    rw [ZMod.natCast_eq_zero_iff, hk, hb₁]; exact ⟨b₁, by ring⟩
  have hcop : Nat.Coprime L b₁ := by
    have h1 := Nat.gcd_mul_left d L b₁
    rw [← hk, ← hb₁, hdb] at h1
    exact Nat.eq_of_mul_eq_mul_left (show 0 < d by lia) (by rw [← h1, Nat.mul_one])
  let B := rowHom (k := k) hLb
  have hBs : B (s : ZMod L) = (d : ZMod k) * a := by rw [htw]; exact rowHom_natCast hLb s
  have hBinj : Function.Injective B := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hy' : ((y.val * b : ℕ) : ZMod k) = 0 := by
      rw [Nat.cast_mul]; exact (rowHom_eq hLb y).symm.trans hy
    rw [ZMod.natCast_eq_zero_iff, hk, hb₁, show y.val * (d * b₁) = d * (y.val * b₁) by ring] at hy'
    have h2 := hcop.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_left (by lia) hy')
    have h3 := Nat.eq_zero_of_dvd_of_lt h2 (ZMod.val_lt y)
    exact (ZMod.val_eq_zero y).mp h3
  let f : Fin d × ZMod L → ZMod k := fun p => (p.1.val : ZMod k) * a + B p.2
  have hfinj : Function.Injective f := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    have h0 : ∀ z : ZMod L, ZMod.castHom hdk (ZMod d) (B z) = 0 := by
      intro z
      have hbz : ((b : ℕ) : ZMod d) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]; exact ⟨b₁, hb₁⟩
      rw [show B z = (z.val : ZMod k) * b from rowHom_eq hLb z, map_mul, map_natCast,
        map_natCast, hbz, mul_zero]
    have h1 := congrArg (ZMod.castHom hdk (ZMod d)) h
    simp only [f, map_add, h0, add_zero, map_mul, map_natCast] at h1
    have hu : IsUnit ((a : ℕ) : ZMod d) := (ZMod.isUnit_iff_coprime a d).mpr hda
    have h2 := congrArg ZMod.val (hu.mul_right_cancel h1)
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt x'.isLt]
      at h2
    have hx : x = x' := Fin.ext h2
    subst hx
    exact Prod.ext rfl (hBinj (add_left_cancel h))
  have hfbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hfinj, by rw [Fintype.card_prod, Fintype.card_fin, ZMod.card, ZMod.card, hk]⟩
  let e := Equiv.ofBijective f hfbij
  have he : ∀ v, ((e.symm v).1.val : ZMod k) * a + B (e.symm v).2 = v := fun v =>
    e.apply_symm_apply v
  have hes : ∀ (x : Fin d) (y : ZMod L) (v : ZMod k), (x.val : ZMod k) * a + B y = v →
      e.symm v = (x, y) := fun x y v h => by rw [Equiv.symm_apply_eq]; exact h.symm
  refine ⟨fun v => (e.symm v).1.val, fun v => (e.symm v).2, fun v => (e.symm v).1.isLt,
    fun v => by rw [← rowHom_eq hLb]; exact he v, ?_, ?_, ?_⟩
  · intro v j
    have := hes (e.symm v).1 ((e.symm v).2 - (j : ZMod L)) (v - (j : ZMod k) * b) (by
      rw [map_sub, show B (j : ZMod L) = (j : ZMod k) * b from rowHom_natCast hLb j]
      conv_rhs => rw [← he v]
      ring)
    simp only [this, and_self]
  · intro v h0
    have hlt : (e.symm v).1.val - 1 < d := by have := (e.symm v).1.isLt; lia
    have := hes ⟨(e.symm v).1.val - 1, hlt⟩ (e.symm v).2 (v - (a : ℕ)) (by
      conv_rhs => rw [← he v]
      simp only
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h0)]
      push_cast; ring)
    simp only [this, and_self]
  · intro v h0
    have := hes ⟨d - 1, by lia⟩ ((e.symm v).2 - (s : ZMod L)) (v - (a : ℕ)) (by
      conv_rhs => rw [← he v]
      simp only [h0]
      rw [map_sub, hBs, Nat.cast_sub (by lia)]
      push_cast; ring)
    simp only [this, and_self]

/-- The colouring when the twist `s` (`d a = s b`) is even. -/
theorem exists_square_of_even_twist [NeZero k] (hab : a ≠ b) (hk : k = d * L) (hd : 3 ≤ d)
    (hdo : d % 2 = 1) (hL : 3 ≤ L) (hLo : L % 2 = 1) (hdb : Nat.gcd k b = d)
    (hda : Nat.Coprime a d) {s : ℕ} (hs : s < L) (hse : s % 2 = 0)
    (htw : (d : ZMod k) * a = (s : ZMod k) * b) :
    Nonempty (PairColouring k (a, b) {0, (a : ZMod k), (a : ZMod k) + b, (b : ZMod k)}) := by
  classical
  have : NeZero L := ⟨by lia⟩
  obtain ⟨X, Y, -, he, hb, ha, ha0⟩ := exists_coords hk (by lia) (by lia) hdb hda htw
  have F := sgColouring (k := k) (d := d) (L := L) (s := s) hab hd hdo hL hLo hs hse X Y
    (fun v => by simpa using hb v 1) ha ha0
  refine ⟨F.mono fun v hv => ?_⟩
  obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hv).2
  have hv' := he v
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases (show X v = 0 ∨ X v = 1 by lia) with h | h <;>
    rcases (show (Y v).val = 0 ∨ (Y v).val = 1 by lia) with h' | h' <;>
    rw [h, h'] at hv' <;> simp at hv' <;> simp [← hv']

end coordinates

/-- One jump not coprime to `k`. -/
theorem exists_square_of_not_coprime {k a b : ℕ} [NeZero k] (hko : k % 2 = 1) (hab : a ≠ b)
    (ha2 : 2 * a < k) (hb : 0 < b) (hb2 : 2 * b < k)
    (hconn : Nat.gcd (Nat.gcd k a) b = 1) (hnb : ¬ Nat.Coprime k b) :
    Nonempty (PairColouring k (a, b) {0, (a : ZMod k), (a : ZMod k) + b, (b : ZMod k)}) := by
  classical
  obtain ⟨L, hL⟩ := Nat.gcd_dvd_left k b
  set d := Nat.gcd k b with hd
  have hodd : d % 2 = 1 ∧ L % 2 = 1 := by
    have h := hko; rw [hL, Nat.mul_mod] at h
    rcases Nat.mod_two_eq_zero_or_one d with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one L with h2 | h2 <;> simp [h1, h2] at h ⊢
  have hd1 : d ≠ 1 := hnb
  have hd3 : 3 ≤ d := by lia
  have hdb : d ≤ b := Nat.le_of_dvd hb (Nat.gcd_dvd_right k b)
  have hL1 : L ≠ 1 := by rintro rfl; lia
  have hL3 : 3 ≤ L := by lia
  have : NeZero L := ⟨by lia⟩
  have hda : Nat.Coprime a d := by
    have : Nat.gcd a d = Nat.gcd (Nat.gcd k a) b := by
      rw [hd, ← Nat.gcd_assoc, Nat.gcd_comm a k]
    exact this.trans hconn
  -- the twist
  have hLb : ((L * b : ℕ) : ZMod k) = 0 := by
    obtain ⟨b₁, hb₁⟩ := Nat.gcd_dvd_right k b
    rw [ZMod.natCast_eq_zero_iff]
    refine ⟨b₁, ?_⟩
    calc L * b = L * (d * b₁) := by rw [← hb₁]
      _ = d * L * b₁ := by ring
      _ = k * b₁ := by rw [← hL]
  obtain ⟨s, hs, htw⟩ : ∃ s < L, (d : ZMod k) * a = (s : ZMod k) * b := by
    have hbez := congrArg (Int.cast : ℤ → ZMod k) (Nat.gcd_eq_gcd_ab k b)
    push_cast at hbez
    rw [ZMod.natCast_self, zero_mul, zero_add] at hbez
    let t : ZMod L := ((Nat.gcdB k b * a : ℤ) : ZMod L)
    refine ⟨t.val, ZMod.val_lt t, ?_⟩
    rw [← rowHom_eq hLb t]
    have h1 := ZMod.lift_coe L ⟨(zmultiplesHom (ZMod k)) (b : ZMod k), by
      simpa [zmultiplesHom_apply] using hLb⟩ (Nat.gcdB k b * a : ℤ)
    have h2 : rowHom hLb t = ((Nat.gcdB k b * a : ℤ) : ZMod k) * b := by
      simpa [rowHom, t, zmultiplesHom_apply] using h1
    rw [h2, hd, hbez]; push_cast; ring
  rcases Nat.mod_two_eq_zero_or_one s with hse | hso
  · exact exists_square_of_even_twist hab hL hd3 hodd.1 hL3 hodd.2 rfl hda hs hse htw
  · -- replace `a` by `-a`
    have hna : ((k - a : ℕ) : ZMod k) = -(a : ZMod k) := by
      rw [Nat.cast_sub (by lia), ZMod.natCast_self, zero_sub]
    have hab' : k - a ≠ b := by lia
    have hda' : Nat.Coprime (k - a) d := by
      have h1 : Nat.gcd (k - a) d ∣ a := by
        have h2 := Nat.dvd_sub ((Nat.gcd_dvd_right (k - a) d).trans ⟨L, hL⟩)
          (Nat.gcd_dvd_left (k - a) d)
        rwa [Nat.sub_sub_self (by lia)] at h2
      exact Nat.eq_one_of_dvd_one (hda ▸ Nat.dvd_gcd h1 (Nat.gcd_dvd_right _ _))
    have htw' : (d : ZMod k) * ((k - a : ℕ) : ZMod k) = ((L - s : ℕ) : ZMod k) * b := by
      rw [hna, Nat.cast_sub hs.le, sub_mul, ← htw]
      have : (L : ZMod k) * b = 0 := by rw [← Nat.cast_mul]; exact hLb
      rw [this]; ring
    obtain ⟨F⟩ := exists_square_of_even_twist hab' hL hd3 hodd.1 hL3 hodd.2 rfl hda'
      (s := L - s) (by lia) (by lia) htw'
    have G := (F.negFst hab' hab (by rw [hna, neg_neg])).translate hab (a : ZMod k)
    refine ⟨G.mono fun v hv => ?_⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    simp only [Finset.mem_insert, Finset.mem_singleton, hna] at hu ⊢
    rcases hu with rfl | rfl | rfl | rfl
    · right; left; ring
    · left; ring
    · right; right; right; ring
    · right; right; left; ring

/-- **Every connected 4-regular circulant of odd order `k ≥ 7` has a local 3-colouring whose
class 2 is the 4-cycle `0, a, a + b, b`.** (With 4 vertices in place of the square this is
truth-mines #25; the proof here is independent.)

**奇数位数 `k ≥ 7` の連結な4正則の巡回グラフは、どれも、類2が4サイクル `0, a, a + b, b` である
局所的な3色の彩色を持つ。** -/
theorem exists_squareColouring {k a b : ℕ} [NeZero k] (hko : k % 2 = 1) (hk : 7 ≤ k) (hab : a ≠ b)
    (ha : 0 < a) (ha2 : 2 * a < k) (hb : 0 < b) (hb2 : 2 * b < k)
    (hconn : Nat.gcd (Nat.gcd k a) b = 1) :
    Nonempty (PairColouring k (a, b) {0, (a : ZMod k), (a : ZMod k) + b, (b : ZMod k)}) := by
  classical
  by_cases h1 : Nat.Coprime k b
  · by_cases h2 : Nat.Coprime k a
    · exact ⟨colourPair hab (ZMod.unitOfCoprime a h2.symm) (ZMod.unitOfCoprime b h1.symm)
        (ZMod.coe_unitOfCoprime _ _) (ZMod.coe_unitOfCoprime _ _) ha ha2 hb hb2 hk hko⟩
    · obtain ⟨F⟩ := exists_square_of_not_coprime hko (Ne.symm hab) hb2 ha ha2
        (by rw [Nat.gcd_assoc, Nat.gcd_comm b a, ← Nat.gcd_assoc]; exact hconn) h2
      refine ⟨F.swap.mono fun v hv => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl (by rw [h, add_comm])))
      · exact Or.inr (Or.inl h)
  · exact exists_square_of_not_coprime hko hab ha2 hb hb2 hconn h1

end EcdCirculants
