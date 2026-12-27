import EcdCirculants.Columns
import EcdCirculants.Counting
import EcdCirculants.Instances.ColumnTables

/-!
# Conjecture 5 of Diko–Mazák for 8-regular circulants

`ecdIndexEq_eight_regular_or`: every connected 8-regular circulant `C_n(J)` of odd order has ecd
index 5, unless `n` is one of nine small orders.  The proof follows `docs/r2/`.

The only orders left open here are the nine numbers `n ≤ 45` in `smallOrders`; certificates settle
them in `Instances/SmallEight.lean`.

* If `J` splits into two pairs that both generate subgroups of order `> 16`, the third classes of
  the colourings of the components (`exists_squareColouring`) are placed by counting
  (`ecdIndexEq_two_of_card`).
* Otherwise three jumps generate a subgroup of order `m ∈ {7, 9, 11, 13, 15}`, and a column table
  applies (`ecdIndexEq_of_columnTable`).
-/

namespace EcdCirculants

/-! ### Two pairs with large subgroups -/

/-- The colouring of a component `C_m(a / g, b / g)`, `g = gcd(n, a, b)`. -/
lemma exists_component {n a b : ℕ} (hno : n % 2 = 1) (hab : a ≠ b) (ha : 0 < a) (ha2 : 2 * a < n)
    (hb : 0 < b) (hb2 : 2 * b < n) (hbig : 16 < n / Nat.gcd (Nat.gcd n a) b) :
    ∃ g m a₁ b₁, g = Nat.gcd (Nat.gcd n a) b ∧ n = g * m ∧ 16 < m ∧ a = g * a₁ ∧ b = g * b₁ ∧
      a₁ ≠ b₁ ∧ ∃ S : Finset (ZMod m), S.card ≤ 4 ∧ Nonempty (PairColouring m (a₁, b₁) S) := by
  classical
  set g := Nat.gcd (Nat.gcd n a) b with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ hb
  obtain ⟨m, hm⟩ : g ∣ n := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  obtain ⟨a₁, ha₁⟩ : g ∣ a := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  obtain ⟨b₁, hb₁⟩ : g ∣ b := Nat.gcd_dvd_right _ _
  have hm16 : 16 < m := by
    rwa [show n / g = m by rw [hm]; exact Nat.mul_div_cancel_left _ hg0] at hbig
  have : NeZero m := ⟨by lia⟩
  have hmo : m % 2 = 1 := by
    rw [hm, Nat.mul_mod] at hno
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · simp [h] at hno
    · exact h
  have hab₁ : a₁ ≠ b₁ := fun h => hab (by rw [ha₁, hb₁, h])
  have hlt : ∀ x, 2 * (g * x) < n → 2 * x < m := fun x hx => by
    rw [hm, show 2 * (g * x) = g * (2 * x) by ring] at hx
    exact Nat.lt_of_mul_lt_mul_left hx
  have hpos : ∀ x, 0 < g * x → 0 < x := fun x hx => Nat.pos_of_mul_pos_left hx
  have hcon : Nat.gcd (Nat.gcd m a₁) b₁ = 1 := by
    have h : g * Nat.gcd (Nat.gcd m a₁) b₁ = g * 1 := by
      rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, ← hm, ← ha₁, ← hb₁, ← hg, Nat.mul_one]
    exact Nat.eq_of_mul_eq_mul_left hg0 h
  obtain ⟨F⟩ := exists_squareColouring hmo (by lia) hab₁ (hpos _ (ha₁ ▸ ha)) (hlt _ (ha₁ ▸ ha2))
    (hpos _ (hb₁ ▸ hb)) (hlt _ (hb₁ ▸ hb2)) hcon
  exact ⟨g, m, a₁, b₁, rfl, hm, hm16, ha₁, hb₁, hab₁, _, Finset.card_le_four, ⟨F⟩⟩

lemma image_pairs (a b p q : ℕ) : (Finset.univ.image (fun x : Fin 2 × Bool =>
    if x.2 then (![(a, b), (p, q)] x.1).1 else (![(a, b), (p, q)] x.1).2)) =
    ({a, b, p, q} : Finset ℕ) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists, Fin.exists_fin_two,
    Bool.exists_bool, Finset.mem_insert, Finset.mem_singleton]
  simp
  tauto

lemma injective_pairs {a b p q : ℕ} (h1 : a ≠ b) (h2 : a ≠ p) (h3 : a ≠ q) (h4 : b ≠ p)
    (h5 : b ≠ q) (h6 : p ≠ q) : Function.Injective (fun x : Fin 2 × Bool =>
    if x.2 then (![(a, b), (p, q)] x.1).1 else (![(a, b), (p, q)] x.1).2) := by
  rintro ⟨i, σ⟩ ⟨i', σ'⟩ h
  fin_cases i <;> fin_cases i' <;> cases σ <;> cases σ' <;> simp_all

/-- **Two pairs with large subgroups.** If the jumps split into two pairs that both generate
subgroups of order greater than 16, the ecd index is 5.

**大きい部分群を生成する2つの対。** ジャンプが、位数が16より大きい部分群を生成する2つの対に
分かれるなら、ecd 指数は5である。 -/
theorem ecdIndexEq_of_large_pairs {n a b p q : ℕ} (hJ : GoodJumps n {a, b, p, q})
    (h1 : a ≠ b) (h2 : a ≠ p) (h3 : a ≠ q) (h4 : b ≠ p) (h5 : b ≠ q) (h6 : p ≠ q)
    (hab : 16 < n / Nat.gcd (Nat.gcd n a) b) (hpq : 16 < n / Nat.gcd (Nat.gcd n p) q) :
    EcdIndexEq (C n {a, b, p, q}) 5 := by
  have hno : n % 2 = 1 := Nat.odd_iff.mp hJ.odd
  have : NeZero n := ⟨by lia⟩
  obtain ⟨g, m, a₁, b₁, -, hgm, hm, rfl, rfl, hne, S, hS, ⟨F⟩⟩ := exists_component hno h1
    (hJ.pos _ (by simp)) (hJ.lt _ (by simp)) (hJ.pos _ (by simp)) (hJ.lt _ (by simp)) hab
  obtain ⟨h, k, p₁, q₁, -, hhk, hk, rfl, rfl, hne', T, hT, ⟨G⟩⟩ := exists_component hno h6
    (hJ.pos _ (by simp)) (hJ.lt _ (by simp)) (hJ.pos _ (by simp)) (hJ.lt _ (by simp)) hpq
  have : NeZero m := ⟨by lia⟩
  have : NeZero k := ⟨by lia⟩
  have hST : S.card * T.card ≤ 16 := Nat.mul_le_mul hS hT
  rcases le_total g h with hgh | hgh
  · have := ecdIndexEq_two_of_card (n := n) dvd_rfl hgm hhk hgh hne hne' F G (by lia)
      rfl rfl rfl rfl (injective_pairs h1 h2 h3 h4 h5 h6) (by rw [image_pairs]; exact hJ)
    rwa [image_pairs] at this
  · have hset : ({g * a₁, g * b₁, h * p₁, h * q₁} : Finset ℕ) =
        {h * p₁, h * q₁, g * a₁, g * b₁} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [hset] at hJ ⊢
    have := ecdIndexEq_two_of_card (n := n) dvd_rfl hhk hgm hgh hne' hne G F
      (by rw [mul_comm]; lia) rfl rfl rfl rfl
      (injective_pairs h6 h2.symm h4.symm h3.symm h5.symm h1) (by rw [image_pairs]; exact hJ)
    rwa [image_pairs] at this

/-! ### Three jumps in a small subgroup -/

lemma columnTables_ok : ∀ e ∈ columnTables,
    colCheck e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2 = true := by
  decide +kernel

lemma columnTables_complete : ∀ m ∈ [7, 9, 11, 13, 15], ∀ x₀ ∈ List.range 8, ∀ x₁ ∈ List.range 8,
    ∀ x₂ ∈ List.range 8, (0 < x₀ ∧ x₀ < x₁ ∧ x₁ < x₂ ∧ 2 * x₂ < m ∧
      Nat.gcd (Nat.gcd (Nat.gcd m x₀) x₁) x₂ = 1) →
    (m, x₀, x₁, x₂) ∈ columnTables.map fun e => (e.1, e.2.1, e.2.2.1, e.2.2.2.1) := by
  decide +kernel

/-- Three jumps `x < y < z` that generate a subgroup of order 7, 9, 11, 13 or 15. -/
theorem ecdIndexEq_of_small_triple_sorted {n x y z a q m : ℕ} (hq5 : 5 ≤ q)
    (hJ : GoodJumps n {x, y, z, a}) (hxy : x < y) (hyz : y < z) (hax : a ≠ x) (hay : a ≠ y)
    (haz : a ≠ z) (hq : q = Nat.gcd (Nat.gcd (Nat.gcd n x) y) z) (hnm : n = q * m)
    (hm : m ∈ [7, 9, 11, 13, 15]) (hcon : Nat.gcd a q = 1) :
    EcdIndexEq (C n {x, y, z, a}) 5 := by
  have hno : n % 2 = 1 := Nat.odd_iff.mp hJ.odd
  have : NeZero n := ⟨by lia⟩
  have hm15 : m ≤ 15 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; lia
  have hqo : q % 2 = 1 := by
    rw [hnm, Nat.mul_mod] at hno
    rcases Nat.mod_two_eq_zero_or_one q with h | h
    · simp [h] at hno
    · exact h
  obtain ⟨x₀, rfl⟩ : q ∣ x := hq ▸ ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans
    (Nat.gcd_dvd_right _ _)
  obtain ⟨x₁, rfl⟩ : q ∣ y := hq ▸ (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  obtain ⟨x₂, rfl⟩ : q ∣ z := hq ▸ Nat.gcd_dvd_right _ _
  have h01 : x₀ < x₁ := Nat.lt_of_mul_lt_mul_left hxy
  have h12 : x₁ < x₂ := Nat.lt_of_mul_lt_mul_left hyz
  have h0 : 0 < x₀ := Nat.pos_of_mul_pos_left (hJ.pos (q * x₀) (by simp))
  have h2 : 2 * x₂ < m := by
    have := hJ.lt (q * x₂) (by simp)
    rw [hnm, show 2 * (q * x₂) = q * (2 * x₂) by ring] at this
    exact Nat.lt_of_mul_lt_mul_left this
  have hg : Nat.gcd (Nat.gcd (Nat.gcd m x₀) x₁) x₂ = 1 := by
    have h : q * Nat.gcd (Nat.gcd (Nat.gcd m x₀) x₁) x₂ = q * 1 := by
      rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, ← Nat.gcd_mul_left, ← hnm, ← hq, Nat.mul_one]
    exact Nat.eq_of_mul_eq_mul_left (by lia) h
  have hmem := columnTables_complete m hm x₀ (List.mem_range.mpr (by lia)) x₁
    (List.mem_range.mpr (by lia)) x₂ (List.mem_range.mpr (by lia)) ⟨h0, h01, h12, h2, hg⟩
  obtain ⟨⟨m', x₀', x₁', x₂', T⟩, he, heq⟩ := List.mem_map.mp hmem
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
  have hT := columnTables_ok _ he
  have himg : Finset.univ.image ![q * x₀', q * x₁', q * x₂', a] =
      ({q * x₀', q * x₁', q * x₂', a} : Finset ℕ) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ,
      Finset.mem_insert, Finset.mem_singleton]
    simp [eq_comm]
  have hinj : Function.Injective ![q * x₀', q * x₁', q * x₂', a] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> lia
  have := ecdIndexEq_of_columnTable hnm hq5 hqo (by lia) hcon (by lia) (by lia) (by lia) T hT hinj
    (by rw [himg]; exact hJ)
  rwa [himg] at this

/-- Three distinct jumps, in any order, that generate a subgroup of order 7, 9, 11, 13 or 15. -/
theorem ecdIndexEq_of_small_triple {n x y z a : ℕ}
    (hq5 : 5 ≤ Nat.gcd (Nat.gcd (Nat.gcd n x) y) z)
    (hJ : GoodJumps n {x, y, z, a}) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hax : a ≠ x)
    (hay : a ≠ y) (haz : a ≠ z)
    (hm : n / Nat.gcd (Nat.gcd (Nat.gcd n x) y) z ∈ [7, 9, 11, 13, 15])
    (hcon : Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd n x) y) z) a = 1) :
    EcdIndexEq (C n {x, y, z, a}) 5 := by
  -- the statement is symmetric in `x, y, z`
  have key : ∀ u v w : ℕ, u < v → v < w → ({u, v, w, a} : Finset ℕ) = {x, y, z, a} →
      Nat.gcd (Nat.gcd (Nat.gcd n u) v) w = Nat.gcd (Nat.gcd (Nat.gcd n x) y) z →
      a ≠ u → a ≠ v → a ≠ w → EcdIndexEq (C n {x, y, z, a}) 5 := by
    intro u v w huv hvw hset hgcd h1 h2 h3
    have hdvd : Nat.gcd (Nat.gcd (Nat.gcd n x) y) z ∣ n :=
      ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_left _ _)
    rw [← hset]
    exact ecdIndexEq_of_small_triple_sorted hq5 (hset ▸ hJ) huv hvw h1 h2 h3 hgcd.symm
      (Nat.mul_div_cancel' hdvd).symm hm (by rw [Nat.gcd_comm]; exact hcon)
  have hs : ∀ u v w : ℕ, (∀ t, t = u ∨ t = v ∨ t = w ↔ t = x ∨ t = y ∨ t = z) →
      ({u, v, w, a} : Finset ℕ) = {x, y, z, a} := by
    intro u v w h; ext t
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have := h t; tauto
  have hgc : ∀ u v w : ℕ, (∀ t, (t ∣ u ∧ t ∣ v ∧ t ∣ w) ↔ (t ∣ x ∧ t ∣ y ∧ t ∣ z)) →
      Nat.gcd (Nat.gcd (Nat.gcd n u) v) w = Nat.gcd (Nat.gcd (Nat.gcd n x) y) z := by
    intro u v w h
    refine Nat.dvd_antisymm ?_ ?_ <;> simp only [Nat.dvd_gcd_iff]
    · have h1 := h (Nat.gcd (Nat.gcd (Nat.gcd n u) v) w)
      have h2 := (Nat.dvd_gcd_iff.mp (dvd_refl (Nat.gcd (Nat.gcd (Nat.gcd n u) v) w)))
      have h3 := Nat.dvd_gcd_iff.mp h2.1
      have h4 := Nat.dvd_gcd_iff.mp h3.1
      tauto
    · have h1 := h (Nat.gcd (Nat.gcd (Nat.gcd n x) y) z)
      have h2 := (Nat.dvd_gcd_iff.mp (dvd_refl (Nat.gcd (Nat.gcd (Nat.gcd n x) y) z)))
      have h3 := Nat.dvd_gcd_iff.mp h2.1
      have h4 := Nat.dvd_gcd_iff.mp h3.1
      tauto
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hyz with h3 | h3
  · exact key x y z h1 h3 rfl rfl hax hay haz
  · exact key x z y h2 h3 (hs _ _ _ (by tauto)) (hgc _ _ _ (by tauto)) hax haz hay
  · lia
  · exact key z x y h2 h1 (hs _ _ _ (by tauto)) (hgc _ _ _ (by tauto)) haz hax hay
  · exact key y x z h1 h2 (hs _ _ _ (by tauto)) (hgc _ _ _ (by tauto)) hay hax haz
  · lia
  · exact key y z x h3 h2 (hs _ _ _ (by tauto)) (hgc _ _ _ (by tauto)) hay haz hax
  · exact key z y x h3 h1 (hs _ _ _ (by tauto)) (hgc _ _ _ (by tauto)) haz hay hax

/-! ### The orders of the jumps -/

/-- For divisors `u, w` of `n`, `n / gcd(u, w) = lcm(n / u, n / w)`. -/
lemma div_gcd_eq_lcm {n u w : ℕ} (hn : 0 < n) (hu : u ∣ n) (hw : w ∣ n) :
    n / Nat.gcd u w = Nat.lcm (n / u) (n / w) := by
  obtain ⟨u', hu'⟩ := hu
  obtain ⟨w', hw'⟩ := hw
  have hu0 : 0 < u := Nat.pos_of_dvd_of_pos ⟨u', hu'⟩ hn
  have hw0 : 0 < w := Nat.pos_of_dvd_of_pos ⟨w', hw'⟩ hn
  have hg0 : 0 < Nat.gcd u w := Nat.gcd_pos_of_pos_left _ hu0
  have e1 : n / u = u' := by rw [hu']; exact Nat.mul_div_cancel_left _ hu0
  have e2 : n / w = w' := by rw [hw']; exact Nat.mul_div_cancel_left _ hw0
  rw [e1, e2]
  obtain ⟨r, hr⟩ : Nat.gcd u w ∣ n := (Nat.gcd_dvd_left _ _).trans ⟨u', hu'⟩
  have e3 : n / Nat.gcd u w = r := by
    conv_lhs => rw [hr]
    exact Nat.mul_div_cancel_left _ hg0
  rw [e3]
  refine Nat.dvd_antisymm ?_ (Nat.lcm_dvd ?_ ?_)
  · -- `n ∣ L u` and `n ∣ L w` for `L = lcm u' w'`
    have h1 : n ∣ Nat.lcm u' w' * u := by
      obtain ⟨c, hc⟩ := Nat.dvd_lcm_left u' w'
      exact ⟨c, by rw [hc, hu']; ring⟩
    have h2 : n ∣ Nat.lcm u' w' * w := by
      obtain ⟨c, hc⟩ := Nat.dvd_lcm_right u' w'
      exact ⟨c, by rw [hc]; calc w' * c * w = w * w' * c := by ring
          _ = n * c := by rw [← hw']⟩
    have h3 : n ∣ Nat.lcm u' w' * Nat.gcd u w := by
      rw [← Nat.gcd_mul_left]; exact Nat.dvd_gcd h1 h2
    rw [hr, mul_comm] at h3
    exact Nat.dvd_of_mul_dvd_mul_right hg0 h3
  · obtain ⟨c, hc⟩ := Nat.gcd_dvd_left u w
    refine ⟨c, Nat.eq_of_mul_eq_mul_left hg0 ?_⟩
    calc Nat.gcd u w * r = u * u' := by rw [← hr, ← hu']
      _ = Nat.gcd u w * c * u' := by rw [← hc]
      _ = Nat.gcd u w * (u' * c) := by ring
  · obtain ⟨c, hc⟩ := Nat.gcd_dvd_right u w
    refine ⟨c, Nat.eq_of_mul_eq_mul_left hg0 ?_⟩
    calc Nat.gcd u w * r = w * w' := by rw [← hr, ← hw']
      _ = Nat.gcd u w * c * w' := by rw [← hc]
      _ = Nat.gcd u w * (w' * c) := by ring

/-- Odd numbers from 3 to 15. -/
def oddOrders : List ℕ := [3, 5, 7, 9, 11, 13, 15]

lemma mem_oddOrders {o n : ℕ} (hn : n % 2 = 1) (ho : o ∣ n) (h1 : o ≠ 1) (h16 : o ≤ 16) :
    o ∈ oddOrders := by
  obtain ⟨c, hc⟩ := ho
  have h : o % 2 = 1 := by
    rw [hc, Nat.mul_mod] at hn
    rcases Nat.mod_two_eq_zero_or_one o with h | h
    · simp [h] at hn
    · exact h
  unfold oddOrders
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  lia

lemma star_orders : ∀ x ∈ oddOrders, ∀ a ∈ oddOrders, ∀ b ∈ oddOrders, ∀ c ∈ oddOrders,
    Nat.lcm x a ≤ 16 → Nat.lcm x b ≤ 16 → Nat.lcm x c ≤ 16 →
      Nat.lcm (Nat.lcm (Nat.lcm x a) b) c ∈ 45 :: oddOrders := by
  decide +kernel

lemma triangle_orders : ∀ x ∈ oddOrders, ∀ y ∈ oddOrders, ∀ z ∈ oddOrders,
    Nat.lcm x y ≤ 16 → Nat.lcm x z ≤ 16 → Nat.lcm y z ≤ 16 →
      Nat.lcm (Nat.lcm x y) z ∈ oddOrders := by
  decide +kernel

lemma pair_order {n x y : ℕ} (hn : 0 < n) :
    n / Nat.gcd (Nat.gcd n x) y = Nat.lcm (n / Nat.gcd n x) (n / Nat.gcd n y) := by
  rw [← div_gcd_eq_lcm hn (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)]
  congr 1
  refine Nat.dvd_antisymm (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd
    ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _)))
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)))

lemma next_order {n u y : ℕ} (hn : 0 < n) (hu : u ∣ n) :
    n / Nat.gcd u y = Nat.lcm (n / u) (n / Nat.gcd n y) := by
  rw [← div_gcd_eq_lcm hn hu (Nat.gcd_dvd_left _ _)]
  congr 1
  exact Nat.dvd_antisymm (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans hu) (Nat.gcd_dvd_right _ _)))
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)))

lemma order_mem {n x y : ℕ} (hno : n % 2 = 1) (hx : 0 < x) (hxn : 2 * x < n)
    (h : Nat.lcm (n / Nat.gcd n x) (n / Nat.gcd n y) ≤ 16) : n / Nat.gcd n x ∈ oddOrders := by
  have hn : 0 < n := by lia
  have hpos : ∀ z, 0 < n / Nat.gcd n z := fun z =>
    Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hn)
  refine mem_oddOrders hno (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) (fun h1 => ?_)
    ((Nat.le_of_dvd (Nat.lcm_pos (hpos x) (hpos y)) (Nat.dvd_lcm_left _ _)).trans h)
  have h2 : Nat.gcd n x = n := by
    have := Nat.div_mul_cancel (Nat.gcd_dvd_left n x)
    rw [h1, one_mul] at this; exact this
  have h3 := Nat.le_of_dvd hx (h2 ▸ Nat.gcd_dvd_right n x)
  lia

/-- The orders `n ≤ 45` that need separate certificates. -/
def smallOrders : List ℕ := [9, 11, 13, 15, 21, 27, 33, 39, 45]

/-- If a jump `x` forms small subgroups with all three other jumps, then `n` is small. -/
lemma star_case {n x a b c : ℕ} (hn : 9 ≤ n) (hno : n % 2 = 1)
    (hx : 0 < x ∧ 2 * x < n) (ha : 0 < a ∧ 2 * a < n) (hb : 0 < b ∧ 2 * b < n)
    (hc : 0 < c ∧ 2 * c < n)
    (hcon : ∀ t, t ∣ n → t ∣ x → t ∣ a → t ∣ b → t ∣ c → t = 1)
    (h1 : Nat.lcm (n / Nat.gcd n x) (n / Nat.gcd n a) ≤ 16)
    (h2 : Nat.lcm (n / Nat.gcd n x) (n / Nat.gcd n b) ≤ 16)
    (h3 : Nat.lcm (n / Nat.gcd n x) (n / Nat.gcd n c) ≤ 16) : n ∈ smallOrders := by
  have hn0 : 0 < n := by lia
  have key := star_orders _ (order_mem hno hx.1 hx.2 h1)
    _ (order_mem hno ha.1 ha.2 (by rw [Nat.lcm_comm]; exact h1))
    _ (order_mem hno hb.1 hb.2 (by rw [Nat.lcm_comm]; exact h2))
    _ (order_mem hno hc.1 hc.2 (by rw [Nat.lcm_comm]; exact h3)) h1 h2 h3
  have d1 : Nat.gcd (Nat.gcd n x) a ∣ n := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  rw [← pair_order hn0, ← next_order hn0 d1,
    ← next_order hn0 ((Nat.gcd_dvd_left _ _).trans d1)] at key
  have h : Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd n x) a) b) c = 1 := by
    have e1 := Nat.gcd_dvd_left (Nat.gcd (Nat.gcd (Nat.gcd n x) a) b) c
    have e2 := e1.trans (Nat.gcd_dvd_left _ _)
    have e3 := e2.trans (Nat.gcd_dvd_left _ _)
    exact hcon _ (e3.trans (Nat.gcd_dvd_left _ _)) (e3.trans (Nat.gcd_dvd_right _ _))
      (e2.trans (Nat.gcd_dvd_right _ _)) (e1.trans (Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_right _ _)
  rw [h, Nat.div_one] at key
  unfold oddOrders at key
  unfold smallOrders
  simp only [List.mem_cons, List.not_mem_nil, or_false] at key ⊢
  lia

/-- The orders in the triangle case. -/
lemma triangle_split {n x y z a : ℕ} (hn : 9 ≤ n) (hJ : GoodJumps n {x, y, z, a}) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z)
    (h1 : Nat.lcm (n / Nat.gcd n x) (n / Nat.gcd n y) ≤ 16)
    (h2 : Nat.lcm (n / Nat.gcd n x) (n / Nat.gcd n z) ≤ 16)
    (h3 : Nat.lcm (n / Nat.gcd n y) (n / Nat.gcd n z) ≤ 16) :
    (5 ≤ Nat.gcd (Nat.gcd (Nat.gcd n x) y) z ∧
      n / Nat.gcd (Nat.gcd (Nat.gcd n x) y) z ∈ [7, 9, 11, 13, 15]) ∨ n ∈ smallOrders := by
  have hno : n % 2 = 1 := Nat.odd_iff.mp hJ.odd
  have hn0 : 0 < n := by lia
  have px : 0 < x ∧ 2 * x < n := ⟨hJ.pos _ (by simp), hJ.lt _ (by simp)⟩
  have py : 0 < y ∧ 2 * y < n := ⟨hJ.pos _ (by simp), hJ.lt _ (by simp)⟩
  have pz : 0 < z ∧ 2 * z < n := ⟨hJ.pos _ (by simp), hJ.lt _ (by simp)⟩
  have key := triangle_orders _ (order_mem hno px.1 px.2 h1) _ (order_mem hno py.1 py.2 h3)
    _ (order_mem hno pz.1 pz.2 (by rw [Nat.lcm_comm]; exact h2)) h1 h2 h3
  have d1 : Nat.gcd (Nat.gcd n x) y ∣ n := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  rw [← pair_order hn0, ← next_order hn0 d1] at key
  have dg : Nat.gcd (Nat.gcd (Nat.gcd n x) y) z ∣ n := (Nat.gcd_dvd_left _ _).trans d1
  have hm7 : n / Nat.gcd (Nat.gcd (Nat.gcd n x) y) z ∈ [7, 9, 11, 13, 15] := by
    -- the order is not 3 or 5, because there are three jumps
    have hz' : Nat.gcd (Nat.gcd (Nat.gcd n x) y) z ∣ z := Nat.gcd_dvd_right _ _
    have hy' : Nat.gcd (Nat.gcd (Nat.gcd n x) y) z ∣ y :=
      (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    have hx' : Nat.gcd (Nat.gcd (Nat.gcd n x) y) z ∣ x :=
      ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_right _ _)
    have hm := (Nat.mul_div_cancel' dg).symm
    generalize Nat.gcd (Nat.gcd (Nat.gcd n x) y) z = q at key hx' hy' hz' hm ⊢
    generalize n / q = m at key hm ⊢
    obtain ⟨x₀, hx₀⟩ := hx'
    obtain ⟨y₀, hy₀⟩ := hy'
    obtain ⟨z₀, hz₀⟩ := hz'
    have hlt : ∀ w v, v = q * w → 0 < v ∧ 2 * v < n → 0 < w ∧ 2 * w < m := fun w v hv hw => by
      subst hv
      refine ⟨Nat.pos_of_mul_pos_left hw.1, ?_⟩
      have := hw.2
      rw [hm, show 2 * (q * w) = q * (2 * w) by ring] at this
      exact Nat.lt_of_mul_lt_mul_left this
    have lx := hlt _ _ hx₀ px
    have ly := hlt _ _ hy₀ py
    have lz := hlt _ _ hz₀ pz
    have nxy : x₀ ≠ y₀ := fun h => hxy (by rw [hx₀, hy₀, h])
    have nxz : x₀ ≠ z₀ := fun h => hxz (by rw [hx₀, hz₀, h])
    have nyz : y₀ ≠ z₀ := fun h => hyz (by rw [hy₀, hz₀, h])
    unfold oddOrders at key
    simp only [List.mem_cons, List.not_mem_nil, or_false] at key ⊢
    lia
  by_cases hq5 : 5 ≤ Nat.gcd (Nat.gcd (Nat.gcd n x) y) z
  · exact Or.inl ⟨hq5, hm7⟩
  · -- `n = q m` with `q = 1` or `q = 3`
    right
    have hm := (Nat.mul_div_cancel' dg).symm
    generalize Nat.gcd (Nat.gcd (Nat.gcd n x) y) z = q at hm7 hm hq5
    generalize n / q = m at hm7 hm
    have hqo : q = 1 ∨ q = 3 := by
      have : q % 2 = 1 := by
        rw [hm, Nat.mul_mod] at hno
        rcases Nat.mod_two_eq_zero_or_one q with h | h
        · simp [h] at hno
        · exact h
      lia
    unfold smallOrders
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm7 ⊢
    rcases hqo with rfl | rfl <;> lia

/-- Three jumps that pairwise generate small subgroups. -/
lemma triangle_case {n x y z a : ℕ} (hn : 9 ≤ n) (hJ : GoodJumps n {x, y, z, a}) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) (hax : a ≠ x) (hay : a ≠ y) (haz : a ≠ z)
    (hcon : ∀ t, t ∣ n → t ∣ x → t ∣ y → t ∣ z → t ∣ a → t = 1)
    (h1 : Nat.lcm (n / Nat.gcd n x) (n / Nat.gcd n y) ≤ 16)
    (h2 : Nat.lcm (n / Nat.gcd n x) (n / Nat.gcd n z) ≤ 16)
    (h3 : Nat.lcm (n / Nat.gcd n y) (n / Nat.gcd n z) ≤ 16) :
    EcdIndexEq (C n {x, y, z, a}) 5 ∨ n ∈ smallOrders := by
  rcases triangle_split hn hJ hxy hxz hyz h1 h2 h3 with ⟨hq5, hm7⟩ | h
  · refine Or.inl (ecdIndexEq_of_small_triple hq5 hJ hxy hxz hyz hax hay haz hm7 ?_)
    have e1 := Nat.gcd_dvd_left (Nat.gcd (Nat.gcd (Nat.gcd n x) y) z) a
    have e2 := e1.trans (Nat.gcd_dvd_left _ _)
    have e3 := e2.trans (Nat.gcd_dvd_left _ _)
    exact hcon _ (e3.trans (Nat.gcd_dvd_left _ _)) (e3.trans (Nat.gcd_dvd_right _ _))
      (e2.trans (Nat.gcd_dvd_right _ _)) (e1.trans (Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_right _ _)
  · exact Or.inr h

/-- In a connected circulant, `1` is the only common divisor of `n` and the jumps. -/
lemma eq_one_of_connected {n t : ℕ} {J : Finset ℕ} (hJ : GoodJumps n J)
    (hc : (C n J).Connected) (ht : t ∣ n) (htJ : ∀ j ∈ J, t ∣ j) : t = 1 := by
  have hstep : ∀ u v : ZMod n, (C n J).Reachable u v →
      ZMod.castHom ht (ZMod t) u = ZMod.castHom ht (ZMod t) v := by
    rintro u v ⟨p⟩
    induction p with
    | nil => rfl
    | cons h _ ih =>
      rw [← ih]
      obtain ⟨j, hj, h⟩ := (C_adj_iff hJ).mp h
      have hj0 := (ZMod.natCast_eq_zero_iff j t).mpr (htJ j hj)
      rcases h with h | h
      · rw [h, map_add, map_natCast, hj0, add_zero]
      · rw [h, map_sub, map_natCast, hj0, sub_zero]
  have h := hstep 1 0 (hc.preconnected 1 0)
  rw [map_one, map_zero] at h
  have : ((1 : ℕ) : ZMod t) = 0 := by rw [Nat.cast_one]; exact h
  exact Nat.dvd_one.mp ((ZMod.natCast_eq_zero_iff 1 t).mp this)

/-- Four distinct jumps require `n ≥ 9`. -/
lemma nine_le {n : ℕ} {J : Finset ℕ} (hJ : GoodJumps n J) (hcard : J.card = 4) : 9 ≤ n := by
  by_contra h
  have : J ⊆ Finset.Icc 1 3 := fun j hj => by
    have h1 := hJ.pos j hj
    have h2 := hJ.lt j hj
    exact Finset.mem_Icc.mpr ⟨h1, by lia⟩
  have := Finset.card_le_card this
  simp [hcard] at this

/-- Every connected 8-regular circulant of odd order has ecd index 5, except possibly when `n` is
one of the nine orders in `smallOrders` (which are treated in `Instances/SmallEight.lean`). -/
theorem ecdIndexEq_eight_regular_or {n : ℕ} {J : Finset ℕ} (hJ : GoodJumps n J)
    (hcard : J.card = 4) (hconn : (C n J).Connected) :
    EcdIndexEq (C n J) 5 ∨ n ∈ smallOrders := by
  have hn := nine_le hJ hcard
  have hno : n % 2 = 1 := Nat.odd_iff.mp hJ.odd
  have hn0 : 0 < n := by lia
  have hcon := fun t (ht : t ∣ n) (h : ∀ j ∈ J, t ∣ j) => eq_one_of_connected hJ hconn ht h
  clear hconn
  obtain ⟨a, J', haJ', rfl, hJ'⟩ := Finset.card_eq_succ.mp hcard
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
  have s1 : ({a, b, c, e} : Finset ℕ) = {a, c, b, e} := by ext; simp; tauto
  have s2 : ({a, b, c, e} : Finset ℕ) = {a, e, b, c} := by ext; simp; tauto
  have s3 : ({a, b, c, e} : Finset ℕ) = {a, b, e, c} := by ext; simp; tauto
  have s4 : ({a, b, c, e} : Finset ℕ) = {a, c, e, b} := by ext; simp; tauto
  have s5 : ({a, b, c, e} : Finset ℕ) = {b, c, e, a} := by ext; simp; tauto
  let o : ℕ → ℕ := fun x => n / Nat.gcd n x
  have hsym : ∀ x y, Nat.lcm (o x) (o y) ≤ 16 → Nat.lcm (o y) (o x) ≤ 16 := fun x y h => by
    rwa [Nat.lcm_comm]
  by_cases h1 : 16 < Nat.lcm (o a) (o b) ∧ 16 < Nat.lcm (o c) (o e)
  · refine Or.inl <| ecdIndexEq_of_large_pairs hJ hab hac hae hbc hbe hce (by rw [pair_order hn0]; exact h1.1)
      (by rw [pair_order hn0]; exact h1.2)
  by_cases h2 : 16 < Nat.lcm (o a) (o c) ∧ 16 < Nat.lcm (o b) (o e)
  · rw [s1] at hJ ⊢
    refine Or.inl <| ecdIndexEq_of_large_pairs hJ hac hab hae hbc.symm hce hbe
      (by rw [pair_order hn0]; exact h2.1) (by rw [pair_order hn0]; exact h2.2)
  by_cases h3 : 16 < Nat.lcm (o a) (o e) ∧ 16 < Nat.lcm (o b) (o c)
  · rw [s2] at hJ ⊢
    refine Or.inl <| ecdIndexEq_of_large_pairs hJ hae hab hac hbe.symm hce.symm hbc
      (by rw [pair_order hn0]; exact h3.1) (by rw [pair_order hn0]; exact h3.2)
  rw [not_and_or, not_lt, not_lt] at h1 h2 h3
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  · exact Or.inr (star_case hn hno pa pb pc pe hcon' h1 h2 h3)
  · exact triangle_case hn hJ hab hac hbc hae.symm hbe.symm hce.symm hcon' h1 h2 h3
  · rw [s3] at hJ ⊢
    exact triangle_case hn hJ hab hae hbe hac.symm hbc.symm hce
      (fun t h0 ha hb he hc => hcon' t h0 ha hb hc he) h1 h3 h2
  · exact Or.inr (star_case hn hno pb pa pc pe (fun t h0 hb ha hc he => hcon' t h0 ha hb hc he)
      (hsym _ _ h1) h3 h2)
  · rw [s4] at hJ ⊢
    exact triangle_case hn hJ hac hae hce hab.symm hbc hbe
      (fun t h0 ha hc he hb => hcon' t h0 ha hb hc he) h2 h3 h1
  · exact Or.inr (star_case hn hno pc pa pb pe (fun t h0 hc ha hb he => hcon' t h0 ha hb hc he)
      (hsym _ _ h2) (hsym _ _ h3) h1)
  · exact Or.inr (star_case hn hno pe pa pb pc (fun t h0 he ha hb hc => hcon' t h0 ha hb hc he)
      (hsym _ _ h3) (hsym _ _ h2) (hsym _ _ h1))
  · rw [s5] at hJ ⊢
    exact triangle_case hn hJ hbc hbe hce hab hac hae
      (fun t h0 hb hc he ha => hcon' t h0 ha hb hc he) h3 h2 h1

end EcdCirculants
