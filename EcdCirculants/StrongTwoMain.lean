import EcdCirculants.StrongTwo
import Mathlib.Data.Finset.Sort

/-!
# `StrongFor 2`: four jumps

The case distinction for `strongFor_two`, and the consequence for six jumps and large `n`.
-/

namespace EcdCirculants

lemma pair_disjoint {a b c d : ℕ} (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c) (h4 : b ≠ d) :
    Disjoint ({a, b} : Finset ℕ) {c, d} := by
  simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
  rintro x (rfl | rfl) (h | h)
  exacts [h1 h, h2 h, h3 h, h4 h]

lemma four_perm' (a b c d : ℕ) :
    ({a, b, c, d} : Finset ℕ) = {a, b, d, c} ∧ ({a, b, c, d} : Finset ℕ) = {a, c, d, b} ∧
    ({a, b, c, d} : Finset ℕ) = {b, c, d, a} ∧ ({a, b, c, d} : Finset ℕ) = {a, d} ∪ {b, c} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] <;> tauto

/-- Three jumps with a common divisor `q`, `n = q m`. -/
lemma avoidsTwo_of_common_divisor {n q x y z a : ℕ} (hqn : q ∣ n) (hq5 : 5 ≤ q)
    (hm : n / q ∈ [7, 9, 11, 13, 15]) (hJ : GoodJumps n {x, y, z, a}) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (hx : q ∣ x) (hy : q ∣ y) (hz : q ∣ z)
    (hcon : ∀ t, t ∣ n → t ∣ x → t ∣ y → t ∣ z → t ∣ a → t = 1) : AvoidsTwo n {x, y, z, a} := by
  obtain ⟨x₀, rfl⟩ := hx
  obtain ⟨y₀, rfl⟩ := hy
  obtain ⟨z₀, rfl⟩ := hz
  have hd := Nat.gcd_dvd_right a q
  exact avoidsTwo_of_small_triple (Nat.mul_div_cancel' hqn).symm hq5 hm hJ
    (fun h => hxy (by rw [h])) (fun h => hxz (by rw [h])) (fun h => hyz (by rw [h]))
    (hcon _ (hd.trans hqn) (hd.trans ⟨x₀, rfl⟩) (hd.trans ⟨y₀, rfl⟩) (hd.trans ⟨z₀, rfl⟩)
      (Nat.gcd_dvd_left _ _))

/-- The orders 33, 39 and 45. -/
lemma avoidsTwo_of_medium {n : ℕ} {J : Finset ℕ} (hn : n = 33 ∨ n = 39 ∨ n = 45)
    (hJ : GoodJumps n J) (hcard : J.card = 4)
    (hcon : ∀ t, t ∣ n → (∀ j ∈ J, t ∣ j) → t = 1) : AvoidsTwo n J := by
  classical
  let e := J.orderEmbOfFin hcard
  have hmem : ∀ i, e i ∈ J := fun i => J.orderEmbOfFin_mem hcard i
  have hsurj : ∀ l ∈ J, l = e 0 ∨ l = e 1 ∨ l = e 2 ∨ l = e 3 := fun l hl => by
    have : l ∈ Set.range e := by rw [Finset.range_orderEmbOfFin J hcard]; exact hl
    obtain ⟨i, rfl⟩ := this
    fin_cases i <;> simp
  have h01 : e 0 < e 1 := e.strictMono (by decide)
  have h12 : e 1 < e 2 := e.strictMono (by decide)
  have h23 : e 2 < e 3 := e.strictMono (by decide)
  have hJe : J = {e 0, e 1, e 2, e 3} := by
    ext l
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨hsurj l, ?_⟩
    rintro (rfl | rfl | rfl | rfl) <;> exact hmem _
  have p0 := hJ.pos _ (hmem 0)
  have l3 := hJ.lt _ (hmem 3)
  generalize e 0 = a at *
  generalize e 1 = b at *
  generalize e 2 = c at *
  generalize e 3 = d at *
  subst hJe
  have hcon' : ∀ t, t ∣ n → t ∣ a → t ∣ b → t ∣ c → t ∣ d → t = 1 := by
    intro t h0 h1 h2 h3 h4
    refine hcon t h0 fun j hj => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> assumption
  have hg : Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd n a) b) c) d = 1 := by
    have d1 := Nat.gcd_dvd_left (Nat.gcd (Nat.gcd (Nat.gcd n a) b) c) d
    have d2 := d1.trans (Nat.gcd_dvd_left _ _)
    have d3 := d2.trans (Nat.gcd_dvd_left _ _)
    exact hcon' _ (d3.trans (Nat.gcd_dvd_left _ _)) (d3.trans (Nat.gcd_dvd_right _ _))
      (d2.trans (Nat.gcd_dvd_right _ _)) (d1.trans (Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_right _ _)
  have key : ∀ e k, allQuads n e k = true → d < k →
      threeDiv e a b c d = true ∨ quad2OK n a b c d = true := by
    intro e k H hk
    simp only [allQuads, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
      bne_iff_ne] at H
    rcases H d hk c h23 b h12 a h01 with h | h | h | h
    · lia
    · exact Or.inl h
    · exact absurd hg h
    · exact Or.inr h
  have hquad : quad2OK n a b c d = true → AvoidsTwo n {a, b, c, d} := fun h =>
    avoidsTwo_of_quad2 hJ (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) h
  have hno3 : ∀ e, d < e → threeDiv e a b c d ≠ true := by
    intro e he h
    simp only [threeDiv, Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt (h23.trans he),
      Nat.mod_eq_of_lt (h12.trans (h23.trans he)),
      Nat.mod_eq_of_lt (h01.trans (h12.trans (h23.trans he))), Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq] at h
    lia
  rcases hn with rfl | rfl | rfl
  · exact hquad ((key 33 17 allQuads_33 (by lia)).resolve_left (hno3 33 (by lia)))
  · exact hquad ((key 39 20 allQuads_39 (by lia)).resolve_left (hno3 39 (by lia)))
  · rcases key 5 23 allQuads_45 (by lia) with h | h
    · simp only [threeDiv, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      have D : ∀ u, u % 5 = 0 → 5 ∣ u := fun u => Nat.dvd_of_mod_eq_zero
      obtain ⟨s1, s2, s3, -⟩ := four_perm' a b c d
      rcases h with ((⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩
      · exact avoidsTwo_of_common_divisor (q := 5) (by norm_num) le_rfl (by decide) hJ (by lia)
          (by lia) (by lia) (D _ h1) (D _ h2) (D _ h3) hcon'
      · rw [s1] at hJ ⊢
        exact avoidsTwo_of_common_divisor (q := 5) (by norm_num) le_rfl (by decide) hJ (by lia)
          (by lia) (by lia) (D _ h1) (D _ h2) (D _ h3)
          fun t h0 ha hb hd hc => hcon' t h0 ha hb hc hd
      · rw [s2] at hJ ⊢
        exact avoidsTwo_of_common_divisor (q := 5) (by norm_num) le_rfl (by decide) hJ (by lia)
          (by lia) (by lia) (D _ h1) (D _ h2) (D _ h3)
          fun t h0 ha hc hd hb => hcon' t h0 ha hb hc hd
      · rw [s3] at hJ ⊢
        exact avoidsTwo_of_common_divisor (q := 5) (by norm_num) le_rfl (by decide) hJ (by lia)
          (by lia) (by lia) (D _ h1) (D _ h2) (D _ h3)
          fun t h0 hb hc hd ha => hcon' t h0 ha hb hc hd
    · exact hquad h

/-- **Four jumps.** For every connected set of four jumps and odd `n`, the last class of a colouring can
avoid any two vertices.

**4つのジャンプ。** 奇数位数の連結な8正則の巡回グラフでは、どの2頂点も、彩色の最後の類が通らない
ようにできる。 -/
theorem strongFor_two : StrongFor 2 := by
  classical
  intro n J hJ hcard hg _
  have hn := nine_le hJ hcard
  have hno : n % 2 = 1 := Nat.odd_iff.mp hJ.odd
  have hn0 : 0 < n := by lia
  have : NeZero n := ⟨by lia⟩
  have hcon : ∀ t, t ∣ n → (∀ j ∈ J, t ∣ j) → t = 1 := fun t ht h =>
    Nat.dvd_one.mp (hg ▸ Nat.dvd_gcd ht (Finset.dvd_gcd fun j hj => h j hj))
  rcases Nat.lt_or_ge 31 n with h31 | h31
  swap
  · obtain ⟨S, hS, F⟩ := exists_quadColouring_le hno hn h31 hcard
      (fun l hl => ⟨hJ.pos l hl, hJ.lt l hl⟩) hcon
    have hcard' : J.card = 4 := hcard
    rw [← hcard'] at F
    obtain ⟨F⟩ := F
    exact avoidsTwo_of_card F (by lia)
  by_cases hsm : n = 33 ∨ n = 39 ∨ n = 45
  · exact avoidsTwo_of_medium hsm hJ hcard hcon
  have hns : n ∉ smallOrders := by
    simp only [smallOrders, List.mem_cons, List.not_mem_nil, or_false]; lia
  have hcard4 : J.card = 3 + 1 := hcard
  obtain ⟨a, J', haJ', rfl, hJ'⟩ := Finset.card_eq_succ.mp hcard4
  obtain ⟨b, c, e, hbc, hbe, hce, rfl⟩ := Finset.card_eq_three.mp hJ'
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at haJ'
  obtain ⟨hab, hac, hae⟩ : a ≠ b ∧ a ≠ c ∧ a ≠ e := haJ'
  have hcon' : ∀ t, t ∣ n → t ∣ a → t ∣ b → t ∣ c → t ∣ e → t = 1 := by
    intro t h0 h1 h2 h3 h4
    refine hcon t h0 fun j hj => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> assumption
  have pa : 0 < a ∧ 2 * a < n := ⟨hJ.pos _ (by simp), hJ.lt _ (by simp)⟩
  have pb : 0 < b ∧ 2 * b < n := ⟨hJ.pos _ (by simp), hJ.lt _ (by simp)⟩
  have pc : 0 < c ∧ 2 * c < n := ⟨hJ.pos _ (by simp), hJ.lt _ (by simp)⟩
  have pe : 0 < e ∧ 2 * e < n := ⟨hJ.pos _ (by simp), hJ.lt _ (by simp)⟩
  obtain ⟨u1, u2, -⟩ := four_split a b c e
  obtain ⟨s3, s4, s5, u3⟩ := four_perm' a b c e
  let o : ℕ → ℕ := fun x => n / Nat.gcd n x
  have hsym : ∀ x y, Nat.lcm (o x) (o y) ≤ 16 → Nat.lcm (o y) (o x) ≤ 16 := fun x y h => by
    rwa [Nat.lcm_comm]
  -- three jumps whose orders have pairwise least common multiples at most 16
  have tri : ∀ {x y z w : ℕ}, GoodJumps n {x, y, z, w} → x ≠ y → x ≠ z → y ≠ z →
      (∀ t, t ∣ n → t ∣ x → t ∣ y → t ∣ z → t ∣ w → t = 1) → Nat.lcm (o x) (o y) ≤ 16 →
      Nat.lcm (o x) (o z) ≤ 16 → Nat.lcm (o y) (o z) ≤ 16 → AvoidsTwo n {x, y, z, w} := by
    intro x y z w hJ hxy hxz hyz hc h1 h2 h3
    obtain ⟨h5, hm⟩ := (triangle_split hn hJ hxy hxz hyz h1 h2 h3).resolve_right hns
    have d1 := Nat.gcd_dvd_left (Nat.gcd (Nat.gcd n x) y) z
    have d2 := d1.trans (Nat.gcd_dvd_left _ _)
    exact avoidsTwo_of_common_divisor (d2.trans (Nat.gcd_dvd_left _ _)) h5 hm hJ hxy hxz hyz
      (d2.trans (Nat.gcd_dvd_right _ _)) (d1.trans (Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_right _ _) hc
  by_cases h1 : 16 < Nat.lcm (o a) (o b) ∧ 16 < Nat.lcm (o c) (o e)
  · rw [u1] at hJ ⊢
    exact avoidsTwo_of_two_large_pairs hJ hab hce (pair_disjoint hac hae hbc hbe)
      (by rw [pair_order hn0]; exact h1.1) (by rw [pair_order hn0]; exact h1.2)
  by_cases h2 : 16 < Nat.lcm (o a) (o c) ∧ 16 < Nat.lcm (o b) (o e)
  · rw [u2] at hJ ⊢
    exact avoidsTwo_of_two_large_pairs hJ hac hbe (pair_disjoint hab hae hbc.symm hce)
      (by rw [pair_order hn0]; exact h2.1) (by rw [pair_order hn0]; exact h2.2)
  by_cases h3 : 16 < Nat.lcm (o a) (o e) ∧ 16 < Nat.lcm (o b) (o c)
  · rw [u3] at hJ ⊢
    exact avoidsTwo_of_two_large_pairs hJ hae hbc (pair_disjoint hab hac hbe.symm hce.symm)
      (by rw [pair_order hn0]; exact h3.1) (by rw [pair_order hn0]; exact h3.2)
  rw [not_and_or, not_lt, not_lt] at h1 h2 h3
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  · exact absurd (star_case hn hno pa pb pc pe hcon' h1 h2 h3) hns
  · exact tri hJ hab hac hbc hcon' h1 h2 h3
  · rw [s3] at hJ ⊢
    exact tri hJ hab hae hbe (fun t h0 ha hb he hc => hcon' t h0 ha hb hc he) h1 h3 h2
  · exact absurd (star_case hn hno pb pa pc pe (fun t h0 hb ha hc he => hcon' t h0 ha hb hc he)
      (hsym _ _ h1) h3 h2) hns
  · rw [s4] at hJ ⊢
    exact tri hJ hac hae hce (fun t h0 ha hc he hb => hcon' t h0 ha hb hc he) h2 h3 h1
  · exact absurd (star_case hn hno pc pa pb pe (fun t h0 hc ha hb he => hcon' t h0 ha hb hc he)
      (hsym _ _ h2) (hsym _ _ h3) h1) hns
  · exact absurd (star_case hn hno pe pa pb pc (fun t h0 he ha hb hc => hcon' t h0 ha hb hc he)
      (hsym _ _ h3) (hsym _ _ h2) (hsym _ _ h1)) hns
  · rw [s5] at hJ ⊢
    exact tri hJ hbc hbe hce (fun t h0 hb hc he ha => hcon' t h0 ha hb hc he) h3 h2 h1

end EcdCirculants
