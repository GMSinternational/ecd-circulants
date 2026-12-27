import EcdCirculants.TwelvePairs
import EcdCirculants.TwelveQuad
import EcdCirculants.SextCases

/-!
# Conjecture 5 for 12-regular circulants (`r = 3`) of odd order greater than 465, except 945

`ecdIndexEq_twelve_regular_large`.  By the finite statement in `SextOrders.lean`, the six jumps
either split into three pairs that generate subgroups of order greater than 32
(`ecdIndexEq_of_pair_orders`), or four of them generate a subgroup of order at most 31
(`ecdIndexEq_of_medium_quadruple`, `ecdIndexEq_of_small_quadruple_index`), or `n ≤ 465`, or
`n = 945`.
-/

namespace EcdCirculants

/-- Orders greater than 32 are replaced by 33. -/
def cap (x : ℕ) : ℕ := if x ≤ 32 then x else 33

lemma cap_mono {x y : ℕ} (h : x ≤ y) : cap x ≤ cap y := by
  unfold cap; split_ifs <;> lia

lemma cap_mem {x : ℕ} (h0 : 0 < x) (ho : x % 2 = 1) (h1 : x ≠ 1) : cap x ∈ ordVals := by
  simp only [ordVals, List.mem_cons, List.not_mem_nil, or_false]
  unfold cap; split_ifs <;> lia

lemma cap_lt {x : ℕ} (h : cap x < 33) : cap x = x := by
  unfold cap at h ⊢; split_ifs at h ⊢ <;> lia

lemma cap_lg {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (ox : x % 2 = 1) (oy : y % 2 = 1)
    (h : lg (cap x) (cap y) = true) : 32 < Nat.lcm x y := by
  have l1 := Nat.le_of_dvd (Nat.lcm_pos hx hy) (Nat.dvd_lcm_left x y)
  have l2 := Nat.le_of_dvd (Nat.lcm_pos hx hy) (Nat.dvd_lcm_right x y)
  by_cases h1 : x ≤ 32
  · by_cases h2 : y ≤ 32
    · simp only [lg, cap, if_pos h1, if_pos h2, Bool.or_eq_true, beq_iff_eq, Nat.blt_eq] at h
      rcases h with (h | h) | h
      · lia
      · lia
      · exact h
    · lia
  · lia

lemma cap_sm {x y : ℕ} (h : lg (cap x) (cap y) = false) : cap x = x ∧ cap y = y := by
  simp only [lg, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  have key : ∀ z, cap z ≠ 33 → cap z = z := fun z hz => by
    unfold cap at hz ⊢; split_ifs at hz ⊢ <;> first | rfl | exact absurd rfl hz
  exact ⟨key x h.1.1, key y h.1.2⟩

/-- A jump of order 3 is `n / 3`. -/
lemma three_mul_of_order {n x : ℕ} (h0 : 0 < x) (h2 : 2 * x < n) (h : n / Nat.gcd n x = 3) :
    3 * x = n := by
  have h1 : n = Nat.gcd n x * (n / Nat.gcd n x) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  rw [h] at h1
  obtain ⟨c, hc⟩ := Nat.gcd_dvd_right n x
  generalize Nat.gcd n x = g at h1 hc
  have hc1 : c = 1 := by
    have c0 : c ≠ 0 := fun h => by rw [h, mul_zero] at hc; lia
    by_contra hc1
    have := Nat.mul_le_mul_left g (show 2 ≤ c by lia)
    lia
  rw [hc1, mul_one] at hc
  lia

/-- If all orders of the jumps divide `M`, then `n` divides `M`. -/
lemma dvd_of_orders_dvd {n M : ℕ} {J : Finset ℕ} (hn : 0 < n)
    (hcon : ∀ t, t ∣ n → (∀ j ∈ J, t ∣ j) → t = 1) (h : ∀ j ∈ J, n / Nat.gcd n j ∣ M) : n ∣ M := by
  have h2 : n / Nat.gcd n M = 1 := by
    refine hcon _ (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) fun j hj => ?_
    have h3 : n / Nat.gcd n j ∣ Nat.gcd n M :=
      Nat.dvd_gcd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) (h j hj)
    have h4 : n / Nat.gcd n M ∣ n / (n / Nat.gcd n j) :=
      Nat.div_dvd_div_left (Nat.gcd_dvd_left _ _) h3
    rw [Nat.div_div_self (Nat.gcd_dvd_left _ _) hn.ne'] at h4
    exact h4.trans (Nat.gcd_dvd_right _ _)
  have h3 := Nat.div_mul_cancel (Nat.gcd_dvd_left n M)
  rw [h2, one_mul] at h3
  exact h3 ▸ Nat.gcd_dvd_right n M

lemma dvd_lcm6 (o : Fin 6 → ℕ) (i : Fin 6) : o i ∣
    Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm (o 0) (o 1)) (o 2)) (o 3)) (o 4)) (o 5) := by
  have a5 := Nat.dvd_lcm_left (Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm (o 0) (o 1)) (o 2)) (o 3))
    (o 4)) (o 5)
  have a4 := (Nat.dvd_lcm_left (Nat.lcm (Nat.lcm (Nat.lcm (o 0) (o 1)) (o 2)) (o 3)) (o 4)).trans a5
  have a3 := (Nat.dvd_lcm_left (Nat.lcm (Nat.lcm (o 0) (o 1)) (o 2)) (o 3)).trans a4
  have a2 := (Nat.dvd_lcm_left (Nat.lcm (o 0) (o 1)) (o 2)).trans a3
  fin_cases i
  · exact (Nat.dvd_lcm_left _ _).trans a2
  · exact (Nat.dvd_lcm_right _ _).trans a2
  · exact (Nat.dvd_lcm_right _ _).trans a3
  · exact (Nat.dvd_lcm_right _ _).trans a4
  · exact (Nat.dvd_lcm_right _ _).trans a5
  · exact Nat.dvd_lcm_right _ _

/-- The case distinction for an enumeration of the jumps by nondecreasing order. -/
lemma twelve_split_enum {n : ℕ} {J : Finset ℕ} (hJ : GoodJumps n J) (hbig : 465 < n) (h945 : n ≠ 945)
    (hcon : ∀ t, t ∣ n → (∀ j ∈ J, t ∣ j) → t = 1) (e o : Fin 6 → ℕ)
    (ho : ∀ i, o i = n / Nat.gcd n (e i)) (hinj : Function.Injective e) (heJ : ∀ i, e i ∈ J)
    (hsurj : ∀ j ∈ J, ∃ i, e i = j) (hmono : Monotone o) :
    (∃ x₁ x₂ x₃ x₄ x₅ x₆, [x₁, x₂, x₃, x₄, x₅, x₆].Nodup ∧
      J = [x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧
      32 < Nat.lcm (n / Nat.gcd n x₁) (n / Nat.gcd n x₂) ∧
      32 < Nat.lcm (n / Nat.gcd n x₃) (n / Nat.gcd n x₄) ∧
      32 < Nat.lcm (n / Nat.gcd n x₅) (n / Nat.gcd n x₆)) ∨
    ∃ x₁ x₂ y₁ y₂ y₃ y₄, [x₁, x₂, y₁, y₂, y₃, y₄].Nodup ∧
      J = [x₁, x₂, y₁, y₂, y₃, y₄].toFinset ∧
      Nat.lcm (Nat.lcm (Nat.lcm (n / Nat.gcd n y₁) (n / Nat.gcd n y₂)) (n / Nat.gcd n y₃))
        (n / Nat.gcd n y₄) ≤ 31 := by
  have hn : 0 < n := by lia
  have ho0 : ∀ i, 0 < o i := fun i => by
    rw [ho]; exact Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) hn
  have hoo : ∀ i, o i % 2 = 1 := fun i => by
    rw [ho]
    have h : n = Nat.gcd n (e i) * (n / Nat.gcd n (e i)) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
    exact Nat.odd_iff.mp (hJ.odd.of_dvd_nat ⟨_, h.trans (mul_comm _ _)⟩)
  have ho1 : ∀ i, o i ≠ 1 := fun i h => by
    rw [ho] at h
    have h1 := Nat.div_mul_cancel (Nat.gcd_dvd_left n (e i))
    rw [h, one_mul] at h1
    have h2 := Nat.le_of_dvd (hJ.pos _ (heJ i)) (Nat.gcd_dvd_right n (e i))
    have h3 := hJ.lt _ (heJ i)
    lia
  have hJl : ∀ l : List (Fin 6), (∀ i, i ∈ l) → J = (l.map e).toFinset := fun l hl => by
    ext j
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨fun hj => (hsurj j hj).imp fun i hi => ⟨hl i, hi⟩, fun ⟨i, _, hi⟩ => hi ▸ heJ i⟩
  have h33 : ¬ (cap (o 0) = 3 ∧ cap (o 1) = 3) := fun ⟨h0, h1⟩ => by
    rw [cap_lt (h0 ▸ by norm_num), ho] at h0
    rw [cap_lt (h1 ▸ by norm_num), ho] at h1
    have k0 := three_mul_of_order (hJ.pos _ (heJ 0)) (hJ.lt _ (heJ 0)) h0
    have k1 := three_mul_of_order (hJ.pos _ (heJ 1)) (hJ.lt _ (heJ 1)) h1
    exact absurd (hinj (Nat.eq_of_mul_eq_mul_left (by norm_num) (k0.trans k1.symm))) (by decide)
  have hlg : ∀ i j, lg (cap (o i)) (cap (o j)) = true →
      32 < Nat.lcm (n / Nat.gcd n (e i)) (n / Nat.gcd n (e j)) := fun i j h => by
    rw [← ho, ← ho]; exact cap_lg (ho0 i) (ho0 j) (hoo i) (hoo j) h
  have htv : ∀ i, cap (o i) ∈ ordVals := fun i => cap_mem (ho0 i) (hoo i) (ho1 i)
  rcases sext_cases (fun i => cap (o i)) htv (fun i j h => cap_mono (hmono h)) h33 with
    ⟨_, _, _, _, _, _, hl, hnd, h1, h2, h3⟩ | ⟨_, _, j₁, j₂, j₃, j₄, hl, hnd, h⟩ | h
  · exact Or.inl ⟨_, _, _, _, _, _, hnd.map hinj, hJl _ hl, hlg _ _ h1, hlg _ _ h2, hlg _ _ h3⟩
  · simp only [sm4, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    have hM := sm4_lcm _ (htv j₁) _ (htv j₂) h1 _ (htv j₃) h2 h4 _ (htv j₄) h3 h5 h6
    rw [(cap_sm h1).1, (cap_sm h1).2, (cap_sm h6).1, (cap_sm h6).2, ho, ho, ho, ho] at hM
    exact Or.inr ⟨_, _, _, _, _, _, hnd.map hinj, hJl _ hl, hM⟩
  · exfalso
    simp only [low6, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at h
    obtain ⟨h5, hle⟩ := h
    have hto : ∀ i, cap (o i) = o i := fun i =>
      cap_lt ((cap_mono (hmono (Fin.le_last i))).trans_lt h5)
    rw [hto, hto, hto, hto, hto, hto] at hle
    have hpos : 0 < Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm (o 0) (o 1)) (o 2)) (o 3)) (o 4))
        (o 5) := Nat.lcm_pos (Nat.lcm_pos (Nat.lcm_pos (Nat.lcm_pos (Nat.lcm_pos (ho0 0)
      (ho0 1)) (ho0 2)) (ho0 3)) (ho0 4)) (ho0 5)
    have := dvd_of_orders_dvd hn hcon fun j hj => by
      obtain ⟨i, rfl⟩ := hsurj j hj
      rw [← ho]; exact dvd_lcm6 o i
    rcases hle with hle | hle
    · exact absurd ((Nat.le_of_dvd hpos this).trans hle) (not_le.mpr hbig)
    · rw [hle] at this
      obtain ⟨c, hc⟩ := this
      rcases Nat.lt_or_ge c 3 with h2 | h2
      · interval_cases c <;> lia
      · have := Nat.mul_le_mul_left n h2
        lia

/-- Six jumps, `n > 465`, `n ≠ 945`: three pairs of order greater than 32, or four jumps in a subgroup
of order at most 31. -/
lemma twelve_split {n : ℕ} {J : Finset ℕ} (hJ : GoodJumps n J) (hcard : J.card = 6)
    (hcon : ∀ t, t ∣ n → (∀ j ∈ J, t ∣ j) → t = 1) (hbig : 465 < n) (h945 : n ≠ 945) :
    (∃ x₁ x₂ x₃ x₄ x₅ x₆, [x₁, x₂, x₃, x₄, x₅, x₆].Nodup ∧
      J = [x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧
      32 < Nat.lcm (n / Nat.gcd n x₁) (n / Nat.gcd n x₂) ∧
      32 < Nat.lcm (n / Nat.gcd n x₃) (n / Nat.gcd n x₄) ∧
      32 < Nat.lcm (n / Nat.gcd n x₅) (n / Nat.gcd n x₆)) ∨
    ∃ x₁ x₂ y₁ y₂ y₃ y₄, [x₁, x₂, y₁, y₂, y₃, y₄].Nodup ∧
      J = [x₁, x₂, y₁, y₂, y₃, y₄].toFinset ∧
      Nat.lcm (Nat.lcm (Nat.lcm (n / Nat.gcd n y₁) (n / Nat.gcd n y₂)) (n / Nat.gcd n y₃))
        (n / Nat.gcd n y₄) ≤ 31 := by
  have hsurj₀ : ∀ j ∈ J, ∃ i, J.orderEmbOfFin hcard i = j := fun j hj => by
    have : j ∈ Set.range (J.orderEmbOfFin hcard) := by
      rw [Finset.range_orderEmbOfFin J hcard]; exact hj
    exact this
  generalize he : (J.orderEmbOfFin hcard : Fin 6 → ℕ) = e₀ at hsurj₀
  have hinj₀ : Function.Injective e₀ := he ▸ (J.orderEmbOfFin hcard).injective
  have hmem₀ : ∀ i, e₀ i ∈ J := fun i => he ▸ J.orderEmbOfFin_mem hcard i
  have hs := Tuple.monotone_sort fun i => n / Nat.gcd n (e₀ i)
  generalize Tuple.sort (fun i => n / Nat.gcd n (e₀ i)) = τ at hs
  exact twelve_split_enum hJ hbig h945 hcon (fun i => e₀ (τ i)) _ (fun _ => rfl)
    (hinj₀.comp τ.injective) (fun i => hmem₀ _)
    (fun j hj => (hsurj₀ j hj).elim fun i hi => ⟨τ.symm i, by simpa using hi⟩) hs

/-- **Conjecture 5 for `r = 3` and `n > 465`.** Every connected 12-regular circulant of odd order
`n > 465` has ecd index 7.

**`r = 3`、`n > 465` の予想5。** 奇数位数 `n > 465` の連結な12正則の巡回グラフの ecd 指数は、
すべて 7 である。 -/
theorem ecdIndexEq_twelve_regular_large {n : ℕ} {J : Finset ℕ} (hJ : GoodJumps n J)
    (hcard : J.card = 6) (hconn : (C n J).Connected) (hbig : 465 < n)
    (h945 : n ≠ 945) : EcdIndexEq (C n J) 7 := by
  have hcon := fun t (ht : t ∣ n) (h : ∀ j ∈ J, t ∣ j) => eq_one_of_connected hJ hconn ht h
  rcases twelve_split hJ hcard hcon hbig h945 with
    ⟨_, _, _, _, _, _, hnd, hJe, h1, h2, h3⟩ | ⟨_, _, _, _, _, _, hnd, hJe, hM⟩
  · exact pm_case hJ hnd hJe h1 h2 h3
  · exact quad_case hJ hbig hcon hnd hJe hM

end EcdCirculants
