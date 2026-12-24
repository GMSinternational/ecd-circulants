import EcdCirculants.QuadMain

/-! # Six jumps of which four generate a small subgroup, used in `LargeTwelve.lean` -/

namespace EcdCirculants

/-- Four jumps that generate a subgroup of order at most 31, for `n > 3360`. -/
lemma quad_case {n x₁ x₂ y₁ y₂ y₃ y₄ : ℕ} {J : Finset ℕ} (hJ : GoodJumps n J) (hbig : 3360 < n)
    (hcon : ∀ t, t ∣ n → (∀ j ∈ J, t ∣ j) → t = 1)
    (hnd : [x₁, x₂, y₁, y₂, y₃, y₄].Nodup) (hJe : J = [x₁, x₂, y₁, y₂, y₃, y₄].toFinset)
    (hM : Nat.lcm (Nat.lcm (Nat.lcm (n / Nat.gcd n y₁) (n / Nat.gcd n y₂)) (n / Nat.gcd n y₃))
      (n / Nat.gcd n y₄) ≤ 31) : EcdIndexEq (C n J) 7 := by
  classical
  have hn : 0 < n := by lia
  have hmem : ∀ y, y ∈ J ↔ y = x₁ ∨ y = x₂ ∨ y = y₁ ∨ y = y₂ ∨ y = y₃ ∨ y = y₄ := fun y => by
    rw [hJe]; simp
  have g1 : Nat.gcd (Nat.gcd n y₁) y₂ ∣ n := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have g2 : Nat.gcd (Nat.gcd (Nat.gcd n y₁) y₂) y₃ ∣ n := (Nat.gcd_dvd_left _ _).trans g1
  rw [← pair_order hn, ← next_order hn g1, ← next_order hn g2] at hM
  obtain ⟨q, hq⟩ : ∃ q, q = Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd n y₁) y₂) y₃) y₄ := ⟨_, rfl⟩
  rw [← hq] at hM
  have q4 : q ∣ y₄ := hq ▸ Nat.gcd_dvd_right _ _
  have q3' : q ∣ Nat.gcd (Nat.gcd (Nat.gcd n y₁) y₂) y₃ := hq ▸ Nat.gcd_dvd_left _ _
  have q3 : q ∣ y₃ := q3'.trans (Nat.gcd_dvd_right _ _)
  have q2' := q3'.trans (Nat.gcd_dvd_left _ _)
  have q2 : q ∣ y₂ := q2'.trans (Nat.gcd_dvd_right _ _)
  have q1' := q2'.trans (Nat.gcd_dvd_left _ _)
  have q1 : q ∣ y₁ := q1'.trans (Nat.gcd_dvd_right _ _)
  obtain ⟨m, hm⟩ : q ∣ n := q1'.trans (Nat.gcd_dvd_left _ _)
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hm; lia
  have hm31 : m ≤ 31 := by rwa [hm, Nat.mul_div_cancel_left _ hq0] at hM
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
  have hhm : h ≤ m := Nat.le_of_dvd (by lia) (hcop.dvd_of_dvd_mul_left (hm ▸ hn'))
  rw [← hU]
  by_cases h15 : m ≤ 15
  · have hq224 : 224 < q := by
      by_contra hle
      have := Nat.mul_le_mul (not_lt.mp hle) h15
      lia
    exact ecdIndexEq_of_small_quadruple_index hm (by lia) h9 hm31 hL hcL a1 hd (hU.symm ▸ hJ) hh
      hcop (by lia)
  · refine ecdIndexEq_of_medium_quadruple hm (by lia) hm31 hL hcL a1 hd (hU.symm ▸ hJ) ?_
    rw [← hh]
    by_contra hle
    have := Nat.mul_le_mul (not_lt.mp hle) (hhm.trans hm31)
    rw [Nat.div_mul_cancel hn'] at this
    lia

end EcdCirculants
