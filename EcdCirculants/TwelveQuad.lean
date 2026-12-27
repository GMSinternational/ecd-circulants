import EcdCirculants.QuadMain

/-! # Six jumps of which four generate a small subgroup, used in `LargeTwelve.lean` -/

namespace EcdCirculants

/-- Four jumps that generate a subgroup of order `m ≤ 31`, as a block, and the other two. -/
lemma quad_split {n x₁ x₂ y₁ y₂ y₃ y₄ : ℕ} {J : Finset ℕ} (hJ : GoodJumps n J)
    (hcon : ∀ t, t ∣ n → (∀ j ∈ J, t ∣ j) → t = 1)
    (hnd : [x₁, x₂, y₁, y₂, y₃, y₄].Nodup) (hJe : J = [x₁, x₂, y₁, y₂, y₃, y₄].toFinset)
    (hM : Nat.lcm (Nat.lcm (Nat.lcm (n / Nat.gcd n y₁) (n / Nat.gcd n y₂)) (n / Nat.gcd n y₃))
      (n / Nat.gcd n y₄) ≤ 31) :
    ∃ (q m h : ℕ) (L : Finset ℕ), n = q * m ∧ m = Nat.lcm (Nat.lcm (Nat.lcm (n / Nat.gcd n y₁)
      (n / Nat.gcd n y₂)) (n / Nat.gcd n y₃)) (n / Nat.gcd n y₄) ∧
      h = Nat.gcd (Nat.gcd n x₁) x₂ ∧ Nat.Coprime h q ∧ h ∣ m ∧ 9 ≤ m ∧ m ≤ 31 ∧ L.card = 4 ∧
      (∀ t, t ∣ m → (∀ l ∈ L, t ∣ l) → t = 1) ∧ L.image (q * ·) ∪ {x₁, x₂} = J ∧
      Disjoint (L.image (q * ·)) {x₁, x₂} ∧ x₁ ≠ x₂ := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by
    have := hJ.odd; rw [h] at this; exact absurd this (by decide)
  have hmem : ∀ y, y ∈ J ↔ y = x₁ ∨ y = x₂ ∨ y = y₁ ∨ y = y₂ ∨ y = y₃ ∨ y = y₄ := fun y => by
    rw [hJe]; simp
  have g1 : Nat.gcd (Nat.gcd n y₁) y₂ ∣ n := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have g2 : Nat.gcd (Nat.gcd (Nat.gcd n y₁) y₂) y₃ ∣ n := (Nat.gcd_dvd_left _ _).trans g1
  rw [← pair_order hn, ← next_order hn g1, ← next_order hn g2] at hM ⊢
  obtain ⟨q, hq⟩ : ∃ q, q = Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd n y₁) y₂) y₃) y₄ := ⟨_, rfl⟩
  rw [← hq] at hM ⊢
  have q4 : q ∣ y₄ := hq ▸ Nat.gcd_dvd_right _ _
  have q3' : q ∣ Nat.gcd (Nat.gcd (Nat.gcd n y₁) y₂) y₃ := hq ▸ Nat.gcd_dvd_left _ _
  have q3 : q ∣ y₃ := q3'.trans (Nat.gcd_dvd_right _ _)
  have q2' := q3'.trans (Nat.gcd_dvd_left _ _)
  have q2 : q ∣ y₂ := q2'.trans (Nat.gcd_dvd_right _ _)
  have q1' := q2'.trans (Nat.gcd_dvd_left _ _)
  have q1 : q ∣ y₁ := q1'.trans (Nat.gcd_dvd_right _ _)
  obtain ⟨m, hm⟩ : q ∣ n := q1'.trans (Nat.gcd_dvd_left _ _)
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hm; lia
  have hmq : n / q = m := by rw [hm, Nat.mul_div_cancel_left _ hq0]
  have hm31 : m ≤ 31 := hmq ▸ hM
  have hmo : m % 2 = 1 := Nat.odd_iff.mp ((Nat.odd_mul.mp (hm ▸ hJ.odd)).2)
  obtain ⟨l₁, rfl⟩ := q1
  obtain ⟨l₂, rfl⟩ := q2
  obtain ⟨l₃, rfl⟩ := q3
  obtain ⟨l₄, rfl⟩ := q4
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b2, b3, b4, b5⟩, ⟨c1, c2, c3⟩, ⟨d1, d2⟩, e1⟩ := hnd
  have hne : ∀ {x y : ℕ}, ¬ q * x = q * y → x ≠ y := fun h e => h (by rw [e])
  let L : Finset ℕ := {l₁, l₂, l₃, l₄}
  have hL : L.card = 4 := Finset.card_eq_succ.mpr ⟨l₁, {l₂, l₃, l₄},
    by simp [hne c1, hne c2, hne c3], rfl, Finset.card_eq_three.mpr
      ⟨l₂, l₃, l₄, hne d1, hne d2, hne e1, rfl⟩⟩
  have himg : L.image (q * ·) = {q * l₁, q * l₂, q * l₃, q * l₄} := by simp [L, Finset.image_insert]
  have hU : L.image (q * ·) ∪ {x₁, x₂} = J := by
    ext y
    rw [hmem, himg]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    clear * -; tauto
  have hd : Disjoint (L.image (q * ·)) {x₁, x₂} := by
    rw [himg, Finset.disjoint_left]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    intro y h h'
    rcases h' with h' | h'
    · rcases h with h | h | h | h
      exacts [a2 (h'.symm.trans h), a3 (h'.symm.trans h), a4 (h'.symm.trans h),
        a5 (h'.symm.trans h)]
    · rcases h with h | h | h | h
      exacts [b2 (h'.symm.trans h), b3 (h'.symm.trans h), b4 (h'.symm.trans h),
        b5 (h'.symm.trans h)]
  have hr := block_bounds hm (hU.symm ▸ hJ)
  have h9 : 9 ≤ m := by
    have hsub : L ⊆ Finset.Icc 1 ((m - 1) / 2) := fun l hl => by
      have := hr l hl
      exact Finset.mem_Icc.mpr (by lia)
    have := Finset.card_le_card hsub
    rw [hL, Nat.card_Icc] at this
    lia
  have hcL : ∀ t, t ∣ m → (∀ l ∈ L, t ∣ l) → t = 1 := fun t ht hl => by
    have h1 : q * t ∣ q := by
      conv_rhs => rw [hq]
      refine Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) ?_) ?_) ?_
      · exact hm ▸ Nat.mul_dvd_mul_left q ht
      all_goals exact Nat.mul_dvd_mul_left q (hl _ (by simp [L]))
    have h2 := Nat.le_of_dvd hq0 h1
    have ht0 : 0 < t := Nat.pos_of_dvd_of_pos ht (by lia)
    by_contra ht1
    have := Nat.mul_le_mul_left q (show 2 ≤ t by lia)
    lia
  obtain ⟨h, hh⟩ : ∃ h, h = Nat.gcd (Nat.gcd n x₁) x₂ := ⟨_, rfl⟩
  have h2 : h ∣ x₂ := hh ▸ Nat.gcd_dvd_right _ _
  have h1' : h ∣ Nat.gcd n x₁ := hh ▸ Nat.gcd_dvd_left _ _
  have h1 := h1'.trans (Nat.gcd_dvd_right _ _)
  have hn' := h1'.trans (Nat.gcd_dvd_left _ _)
  have hcop : Nat.Coprime h q := by
    refine hcon _ ((Nat.gcd_dvd_left _ _).trans hn') fun j hj => ?_
    rcases (hmem j).mp hj with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Nat.gcd_dvd_left _ _).trans h1
    · exact (Nat.gcd_dvd_left _ _).trans h2
    all_goals exact (Nat.gcd_dvd_right _ _).trans (Nat.dvd_mul_right _ _)
  have hhd : h ∣ m := hcop.dvd_of_dvd_mul_left (hm ▸ hn')
  exact ⟨q, m, h, L, hm, hmq.symm, hh, hcop, hhd, h9, hm31, hL, hcL, hU, hd, a1⟩

/-- Four jumps that generate a subgroup of order `m ≤ 31`, and two that generate a subgroup of
index `h`, where one of the placement theorems applies to `m` and `h`. -/
lemma quad_core {n x₁ x₂ y₁ y₂ y₃ y₄ : ℕ} {J : Finset ℕ} (hJ : GoodJumps n J)
    (hcon : ∀ t, t ∣ n → (∀ j ∈ J, t ∣ j) → t = 1)
    (hnd : [x₁, x₂, y₁, y₂, y₃, y₄].Nodup) (hJe : J = [x₁, x₂, y₁, y₂, y₃, y₄].toFinset)
    (hM : Nat.lcm (Nat.lcm (Nat.lcm (n / Nat.gcd n y₁) (n / Nat.gcd n y₂)) (n / Nat.gcd n y₃))
      (n / Nat.gcd n y₄) ≤ 31)
    (H : ∀ q m h, n = q * m → m = Nat.lcm (Nat.lcm (Nat.lcm (n / Nat.gcd n y₁) (n / Nat.gcd n y₂))
      (n / Nat.gcd n y₃)) (n / Nat.gcd n y₄) → h = Nat.gcd (Nat.gcd n x₁) x₂ → Nat.Coprime h q →
        h ∣ m → 9 ≤ m → 17 ≤ m ∧ 16 < n / h ∨ 1 < q ∧ (3 * (h - 1) < q ∨
          2 * h < q ∧ (Nat.Coprime x₁ q ∨ Nat.Coprime x₂ q))) : EcdIndexEq (C n J) 7 := by
  obtain ⟨q, m, h, L, hm, hmM, hh, hcop, hhd, h9, hm31, hL, hcL, hU, hd, a1⟩ :=
    quad_split hJ hcon hnd hJe hM
  have hH := H q m h hm hmM hh hcop hhd h9
  rw [← hU]
  rcases hH with ⟨h17, h16⟩ | ⟨hq1, hqh⟩
  · exact ecdIndexEq_of_medium_quadruple hm h17 hm31 hL hcL a1 hd (hU.symm ▸ hJ) (hh ▸ h16)
  · exact ecdIndexEq_of_small_quadruple_index hm hq1 h9 hm31 hL hcL a1 hd (hU.symm ▸ hJ) hh
      hcop hqh

/-- Four jumps that generate a subgroup of order at most 31, for `n > 465`. -/
lemma quad_case {n x₁ x₂ y₁ y₂ y₃ y₄ : ℕ} {J : Finset ℕ} (hJ : GoodJumps n J) (hbig : 465 < n)
    (hcon : ∀ t, t ∣ n → (∀ j ∈ J, t ∣ j) → t = 1)
    (hnd : [x₁, x₂, y₁, y₂, y₃, y₄].Nodup) (hJe : J = [x₁, x₂, y₁, y₂, y₃, y₄].toFinset)
    (hM : Nat.lcm (Nat.lcm (Nat.lcm (n / Nat.gcd n y₁) (n / Nat.gcd n y₂)) (n / Nat.gcd n y₃))
      (n / Nat.gcd n y₄) ≤ 31) : EcdIndexEq (C n J) 7 := by
  refine quad_core hJ hcon hnd hJe hM fun q m h hm hmM hh hcop hhd h9 => ?_
  have hm31 : m ≤ 31 := hmM ▸ hM
  have hhm : h ≤ m := Nat.le_of_dvd (by lia) hhd
  have hn' : h ∣ n := hhd.trans ⟨q, by rw [hm, mul_comm]⟩
  have hmo : m % 2 = 1 := Nat.odd_iff.mp ((Nat.odd_mul.mp (hm ▸ hJ.odd)).2)
  have hqo : q % 2 = 1 := Nat.odd_iff.mp ((Nat.odd_mul.mp (hm ▸ hJ.odd)).1)
  by_cases h15 : m ≤ 15
  · have hq31 : 31 < q := by
      by_contra hle
      have := Nat.mul_le_mul (not_lt.mp hle) h15
      lia
    have hqh : 3 * (h - 1) < q ∨ 2 * h < q ∧ (Nat.Coprime x₁ q ∨ Nat.Coprime x₂ q) := by
      by_cases h3 : 3 * (h - 1) < q
      · exact Or.inl h3
      have hmq : 465 < q * m := hm ▸ hbig
      have hm15 : m = 15 := by
        by_contra hne
        have h13 : m ≤ 13 := by lia
        have := Nat.mul_le_mul (show q ≤ 35 by lia) h13
        lia
      have hh15 : h = 15 := by
        subst hm15
        have h12 : 12 ≤ h := by lia
        interval_cases h <;> first | rfl | exact absurd hhd (by decide)
      subst hh15
      have hq : q = 37 ∨ q = 41 := by
        have hq42 : q ≤ 42 := by lia
        interval_cases q <;> first | (left; rfl) | (right; rfl) | exact absurd hcop (by decide) | lia
      have hp : q.Prime := by rcases hq with rfl | rfl <;> decide +kernel
      refine Or.inr ⟨by lia, ?_⟩
      by_contra hcon'
      rw [not_or, Nat.coprime_comm, hp.coprime_iff_not_dvd, not_not, Nat.coprime_comm (n := x₂),
        hp.coprime_iff_not_dvd, not_not] at hcon'
      have hqd : q ∣ 15 := by
        rw [hh]; exact Nat.dvd_gcd (Nat.dvd_gcd ⟨m, hm⟩ hcon'.1) hcon'.2
      have := Nat.le_of_dvd (by norm_num) hqd
      lia
    exact Or.inr ⟨by lia, hqh⟩
  · refine Or.inl ⟨by lia, ?_⟩
    by_contra hle
    have ho : n / h % 2 = 1 :=
      Nat.odd_iff.mp (hJ.odd.of_dvd_nat (Nat.div_dvd_of_dvd hn'))
    have := Nat.mul_le_mul (show n / h ≤ 15 by lia) (hhm.trans hm31)
    rw [Nat.div_mul_cancel hn'] at this
    lia

end EcdCirculants
