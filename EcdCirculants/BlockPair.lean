import EcdCirculants.BlockSmall

/-!
# A block in a small subgroup and a pair of index `h`

`n = q m`, the block lies in the subgroup of order `m`, and the pair `a, b` generates the subgroup
of index `h = gcd(n, a, b)`, where `gcd(q, h) = 1`.  Each of the `h` cosets of the pair gets one
4-cycle `x, x + a, x + a + b, x + b`.  If `q ∤ a` and the residues of the `h` base points `x` modulo
`q` differ pairwise by neither `0` nor `± a`, then every residue class modulo `q` contains at most
one vertex `x` or `x + a`, and at most one vertex `x + b` or `x + a + b` (`exists_sparse_shifts`).
Such base points exist if `q > 3 (h - 1)` (`exists_thin_shifts`).
-/

namespace EcdCirculants

/-- Shifts `s v`, `v < h`, for which the residues `v + h s v` in `ℤ_q` differ pairwise by neither
`0` nor `± h c`.  They exist by a greedy choice if `3 (h - 1) < q`, and if `c` is a unit and
`2 h < q` one can take `v + h s v = 2 v h c`. -/
lemma exists_thin_shifts {q h : ℕ} [NeZero q] (hc : Nat.Coprime h q) (c : ℕ)
    (hq : 3 * (h - 1) < q ∨ 2 * h < q ∧ Nat.Coprime c q) :
    ∃ s : ℕ → ZMod q, ∀ v < h, ∀ v' < h, ∀ δ ∈ ({0, (c : ZMod q), -(c : ZMod q)} : Finset (ZMod q)),
      (v : ZMod q) + h * s v = v' + h * s v' + h * δ → v = v' := by
  classical
  have hu : (h : ZMod q) * (h : ZMod q)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one h hc
  suffices H : ∃ s : ℕ → ZMod q, ∀ v < h, ∀ v' < v,
      ∀ δ ∈ ({0, (c : ZMod q), -(c : ZMod q)} : Finset (ZMod q)),
      (v : ZMod q) + h * s v ≠ v' + h * s v' + h * δ by
    obtain ⟨s, hs⟩ := H
    refine ⟨s, fun v hv v' hv' δ hδ he => ?_⟩
    rcases Nat.lt_trichotomy v v' with hlt | heq | hlt
    · refine absurd ?_ (hs v' hv' v hlt (-δ) ?_)
      · linear_combination -he
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hδ ⊢
        rcases hδ with rfl | rfl | rfl <;> simp
    · exact heq
    · exact absurd he (hs v hv v' hlt δ hδ)
  rcases hq with hq | ⟨hq, hcu⟩
  · have key : ∀ k ≤ h, ∃ s : ℕ → ZMod q, ∀ v < k, ∀ v' < v,
        ∀ δ ∈ ({0, (c : ZMod q), -(c : ZMod q)} : Finset (ZMod q)),
        (v : ZMod q) + h * s v ≠ v' + h * s v' + h * δ := by
      intro k
      induction k with
      | zero => exact fun _ => ⟨fun _ => 0, fun v hv => absurd hv (Nat.not_lt_zero _)⟩
      | succ k ih =>
        intro hk
        obtain ⟨s, hs⟩ := ih (by lia)
        let B : Finset (ZMod q) := (Finset.range k).biUnion fun v' =>
          ({0, (c : ZMod q), -(c : ZMod q)} : Finset (ZMod q)).image fun δ =>
            (h : ZMod q)⁻¹ * ((v' : ZMod q) - k) + s v' + δ
        have hB : B.card < q := by
          refine lt_of_le_of_lt ?_ hq
          calc B.card ≤ (Finset.range k).card * 3 :=
                Finset.card_biUnion_le_card_mul _ _ _ fun v' _ =>
                  Finset.card_image_le.trans Finset.card_le_three
            _ ≤ 3 * (h - 1) := by rw [Finset.card_range]; lia
        obtain ⟨t, ht⟩ := exists_free B hB
        refine ⟨Function.update s k t, fun v hv v' hv' δ hδ he => ?_⟩
        rw [Function.update_of_ne (by lia : v' ≠ k)] at he
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | rfl
        · rw [Function.update_of_ne hv.ne] at he
          exact hs v hv v' hv' δ hδ he
        · rw [Function.update_self] at he
          refine ht (Finset.mem_biUnion.mpr ⟨v', Finset.mem_range.mpr hv',
            Finset.mem_image.mpr ⟨δ, hδ, ?_⟩⟩)
          linear_combination (-(h : ZMod q)⁻¹) * he + (t - s v' - δ) * hu
    exact key h le_rfl
  · refine ⟨fun v => 2 * v * c - (h : ZMod q)⁻¹ * v, fun v hv v' hv' δ hδ he => ?_⟩
    have huc : (c : ZMod q) * (c : ZMod q)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one c hcu
    have hz : ∀ x : ℕ, 0 < x → x < q → (x : ZMod q) ≠ 0 := fun x h0 hx h1 =>
      absurd (Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff _ _).mp h1)) hx.not_ge
    have hcan : ∀ y : ZMod q, (h : ZMod q) * (c * y) = 0 → y = 0 := fun y hy => by
      linear_combination ((h : ZMod q)⁻¹ * (c : ZMod q)⁻¹) * hy - (c * (c : ZMod q)⁻¹ * y) * hu
        - y * huc
    obtain ⟨d, rfl⟩ : ∃ d, v = v' + (d + 1) := ⟨v - v' - 1, by lia⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hδ
    push_cast at he
    rcases hδ with rfl | rfl | rfl
    · refine hz (2 * d + 2) (by lia) (by lia) (hcan _ ?_)
      push_cast
      linear_combination he + ((d : ZMod q) + 1) * hu
    · refine hz (2 * d + 1) (by lia) (by lia) (hcan _ ?_)
      push_cast
      linear_combination he + ((d : ZMod q) + 1) * hu
    · refine hz (2 * d + 3) (by lia) (by lia) (hcan _ ?_)
      push_cast
      linear_combination he + ((d : ZMod q) + 1) * hu

/-- Copies of the 4-cycle `0, a, a + b, b` of `C_k(a, b)` in the `h` cosets of `ℤ_n`, `n = h k`, at
most two vertices in every residue class modulo `q`: one on each of the two edges `{0, a}` and
`{b, a + b}`. -/
lemma exists_sparse_shifts {n h k q a b : ℕ} [NeZero n] [NeZero k] [NeZero q] (hn : n = h * k)
    (hqk : q ∣ k) (hc : Nat.Coprime h q) (ha : ¬ q ∣ a)
    (hq : 3 * (h - 1) < q ∨ 2 * h < q ∧ Nat.Coprime a q) :
    ∃ t : ℕ → ZMod k, ∀ r, ((Finset.univ.filter fun w : ZMod n =>
      ((w.val / h : ℕ) : ZMod k) - t (w.val % h) ∈
        ({0, (a : ZMod k), (a : ZMod k) + b, (b : ZMod k)} : Finset (ZMod k))).filter
          fun w => w.val % q = r).card ≤ 2 := by
  classical
  set T : Finset (ZMod k) := {0, (a : ZMod k), (a : ZMod k) + b, (b : ZMod k)}
  have hh : 0 < h := Nat.pos_of_ne_zero fun h0 => NeZero.ne n (by simp [hn, h0])
  let ψ := ZMod.castHom hqk (ZMod q)
  have ha0 : (a : ZMod q) ≠ 0 := fun h0 => ha ((ZMod.natCast_eq_zero_iff a q).mp h0)
  have hψa : ψ a = (a : ZMod q) := map_natCast ψ a
  obtain ⟨s, hs⟩ := exists_thin_shifts hc a hq
  let t : ℕ → ZMod k := fun v => (((s v).val : ℕ) : ZMod k)
  have ht : ∀ v, ψ (t v) = s v := fun v => by
    simp only [t]
    rw [map_natCast, ZMod.natCast_zmod_val]
  refine ⟨t, fun r => ?_⟩
  set W := (Finset.univ.filter fun w : ZMod n =>
    ((w.val / h : ℕ) : ZMod k) - t (w.val % h) ∈ T).filter fun w => w.val % q = r
  let ζ : ZMod n → ZMod k := fun w => ((w.val / h : ℕ) : ZMod k) - t (w.val % h)
  have hval : ∀ w ∈ W, (r : ZMod q) = ((w.val % h : ℕ) : ZMod q) +
      h * (s (w.val % h) + ψ (ζ w)) := fun w hw => by
    have h1 := (Finset.mem_filter.mp hw).2
    have h2 : ψ (ζ w) = ((w.val / h : ℕ) : ZMod q) - s (w.val % h) := by
      simp only [ζ]; rw [map_sub, ht, map_natCast]
    rw [h2, ← h1, ZMod.natCast_mod]
    conv_lhs => rw [← Nat.mod_add_div w.val h]
    push_cast; ring
  have hζ : ∀ w ∈ W, ζ w ∈ T := fun w hw =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
  have huh : (h : ZMod q) * (h : ZMod q)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one h hc
  -- two vertices on parallel copies of the same edge `{e, a + e}` are equal
  have key : ∀ w ∈ W, ∀ w' ∈ W, ∀ e : ZMod k, (ζ w = e ∨ ζ w = a + e) →
      (ζ w' = e ∨ ζ w' = a + e) → w = w' := by
    intro w hw w' hw' e he he'
    have h1 := (hval w hw).symm.trans (hval w' hw')
    have hv : w.val % h = w'.val % h := by
      refine hs _ (Nat.mod_lt _ hh) _ (Nat.mod_lt _ hh) (ψ (ζ w') - ψ (ζ w)) ?_
        (by linear_combination h1)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases he with he | he <;> rcases he' with he' | he' <;> rw [he, he'] <;>
        try simp only [map_add, hψa]
      · left; ring
      · right; left; ring
      · right; right; ring
      · left; ring
    have h2 : ψ (ζ w) = ψ (ζ w') := by
      rw [hv] at h1
      linear_combination (h : ZMod q)⁻¹ * h1 - (ψ (ζ w) - ψ (ζ w')) * huh
    have h3 : ζ w = ζ w' := by
      rcases he with he | he <;> rcases he' with he' | he' <;> rw [he, he'] at h2 ⊢ <;>
        try simp only [map_add, hψa] at h2
      · exact absurd (by linear_combination -h2) ha0
      · exact absurd (by linear_combination h2) ha0
    simp only [ζ, hv, sub_left_inj] at h3
    have hlt : ∀ u : ZMod n, u.val / h < k := fun u =>
      Nat.div_lt_of_lt_mul (hn ▸ ZMod.val_lt u)
    have h4 : w.val / h = w'.val / h := by
      have := congrArg ZMod.val h3
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt _)] using this
    apply ZMod.val_injective n
    rw [← Nat.mod_add_div w.val h, ← Nat.mod_add_div w'.val h, h4, hv]
  have hcl : ∀ w ∈ W, ¬ (ζ w = 0 ∨ ζ w = a + 0) → (ζ w = b ∨ ζ w = a + b) := fun w hw h1 => by
    have := hζ w hw
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at this
    rw [add_zero] at h1
    tauto
  rw [← Finset.card_filter_add_card_filter_not (s := W) (fun w => ζ w = 0 ∨ ζ w = a + 0)]
  refine (Nat.add_le_add (Finset.card_le_one.mpr fun w hw w' hw' => ?_)
    (Finset.card_le_one.mpr fun w hw w' hw' => ?_)).trans (by norm_num : 1 + 1 ≤ 2)
  · obtain ⟨hw, h1⟩ := Finset.mem_filter.mp hw
    obtain ⟨hw', h1'⟩ := Finset.mem_filter.mp hw'
    exact key w hw w' hw' 0 h1 h1'
  · obtain ⟨hw, h1⟩ := Finset.mem_filter.mp hw
    obtain ⟨hw', h1'⟩ := Finset.mem_filter.mp hw'
    exact key w hw w' hw' b (hcl w hw h1) (hcl w' hw' h1')

/-- The vertices whose position in their coset lies in a translate of `S`. -/
lemma card_placed_le {n g m : ℕ} [NeZero n] [NeZero m] (hn : n = g * m) (S : Finset (ZMod m))
    (t : ℕ → ZMod m) :
    (Finset.univ.filter fun w : ZMod n => ((w.val / g : ℕ) : ZMod m) - t (w.val % g) ∈ S).card ≤
      g * S.card := by
  classical
  have hg : 0 < g := Nat.pos_of_ne_zero fun h => NeZero.ne n (by simp [hn, h])
  have h1 : (Finset.range g ×ˢ S).card = g * S.card := by simp
  rw [← h1]
  refine Finset.card_le_card_of_injOn
    (fun w => (w.val % g, ((w.val / g : ℕ) : ZMod m) - t (w.val % g))) (fun w hw => ?_) ?_
  · exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt _ hg), (Finset.mem_filter.mp hw).2⟩
  · intro w _ w' _ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨e1, e2⟩ := he
    rw [e1, sub_left_inj] at e2
    have hlt : ∀ u : ZMod n, u.val / g < m := fun u => Nat.div_lt_of_lt_mul (hn ▸ ZMod.val_lt u)
    have e3 : w.val / g = w'.val / g := by
      have := congrArg ZMod.val e2
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt _)] using this
    apply ZMod.val_injective n
    rw [← Nat.mod_add_div w.val g, ← Nat.mod_add_div w'.val g, e1, e3]

/-- A pair `a, b` of index `h` in `ℤ_n`, `n = q m`, has a colouring whose last class has at most `4 h`
vertices, at most two of them in every residue class modulo `q`. -/
lemma exists_index_pair_colouring {n q m a b h : ℕ} [NeZero n] (hn : n = q * m) (hq1 : 1 < q)
    (hm : 9 ≤ m) (hno : n % 2 = 1) (hab : a ≠ b) (pa : 0 < a ∧ 2 * a < n) (pb : 0 < b ∧ 2 * b < n)
    (hh : h = Nat.gcd (Nat.gcd n a) b) (hc : Nat.Coprime h q)
    (hq : 3 * (h - 1) < q ∨ 2 * h < q ∧ (Nat.Coprime a q ∨ Nat.Coprime b q)) :
    ∃ A : Finset (ZMod n), A.card ≤ h * 4 ∧
      (∀ r, (A.filter fun w => w.val % q = r).card ≤ 2) ∧ Nonempty (BlockColouring n {a, b} 2 A) := by
  classical
  have hn9 : 9 ≤ n := hn ▸ hm.trans (Nat.le_mul_of_pos_left m (by lia))
  have : NeZero m := ⟨by lia⟩
  have : NeZero q := ⟨by lia⟩
  obtain ⟨k, hk⟩ : h ∣ n := hh ▸ (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  obtain ⟨a₁, ha⟩ : h ∣ a := hh ▸ (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  obtain ⟨b₁, hb⟩ : h ∣ b := hh ▸ Nat.gcd_dvd_right _ _
  have h0 : 0 < h := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hk; lia
  have hqk : q ∣ k := hc.symm.dvd_of_dvd_mul_left ⟨m, by rw [← hk, hn]⟩
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hk; lia
  have : NeZero k := ⟨hk0.ne'⟩
  have hk7 : 7 ≤ k := by
    have := Nat.le_of_dvd hk0 hqk
    rcases Nat.lt_or_ge 1 h with h1 | h1
    · have hho : h % 2 = 1 := by
        rw [hk, Nat.mul_mod] at hno
        rcases Nat.mod_two_eq_zero_or_one h with h | h
        · simp [h] at hno
        · exact h
      lia
    · have : h = 1 := by lia
      rw [this, one_mul] at hk
      lia
  have hko : k % 2 = 1 := by
    rw [hk, Nat.mul_mod] at hno
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · simp [h] at hno
    · exact h
  have hab₁ : a₁ ≠ b₁ := fun e => hab (by rw [ha, hb, e])
  have hlt : ∀ x, 2 * (h * x) < n → 2 * x < k := fun x hx => by
    rw [hk, show 2 * (h * x) = h * (2 * x) by ring] at hx
    exact Nat.lt_of_mul_lt_mul_left hx
  have hcon : Nat.gcd (Nat.gcd k a₁) b₁ = 1 := by
    have e : h * Nat.gcd (Nat.gcd k a₁) b₁ = h * 1 := by
      rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, ← hk, ← ha, ← hb, ← hh, Nat.mul_one]
    exact Nat.eq_of_mul_eq_mul_left h0 e
  obtain ⟨G⟩ := exists_squareColouring hko hk7 hab₁ (Nat.pos_of_mul_pos_left (ha ▸ pa.1))
    (hlt _ (ha ▸ pa.2)) (Nat.pos_of_mul_pos_left (hb ▸ pb.1))
    (hlt _ (hb ▸ pb.2)) hcon
  have hnd : ¬ (q ∣ a₁ ∧ q ∣ b₁) := fun hd => by
    have := Nat.dvd_gcd (Nat.dvd_gcd hqk hd.1) hd.2
    rw [hcon, Nat.dvd_one] at this
    lia
  have hcop1 : ∀ {x y : ℕ}, x = h * y → Nat.Coprime x q → Nat.Coprime y q := fun e hx =>
    Nat.Coprime.coprime_mul_left (e ▸ hx)
  have hcnd : ∀ {y : ℕ}, Nat.Coprime y q → ¬ q ∣ y := fun hy hd => by
    have := Nat.dvd_gcd hd dvd_rfl
    rw [hy, Nat.dvd_one] at this
    lia
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ZMod k, ∀ r, ((Finset.univ.filter fun w : ZMod n =>
      ((w.val / h : ℕ) : ZMod k) - t (w.val % h) ∈
        ({0, (a₁ : ZMod k), (a₁ : ZMod k) + b₁, (b₁ : ZMod k)} : Finset (ZMod k))).filter
          fun w => w.val % q = r).card ≤ 2 := by
    have hswap : ({0, (a₁ : ZMod k), (a₁ : ZMod k) + b₁, (b₁ : ZMod k)} : Finset (ZMod k)) =
        {0, (b₁ : ZMod k), (b₁ : ZMod k) + a₁, (a₁ : ZMod k)} := by
      rw [add_comm (b₁ : ZMod k)]
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hcase : (¬ q ∣ a₁ ∧ (3 * (h - 1) < q ∨ 2 * h < q ∧ Nat.Coprime a₁ q)) ∨
        (¬ q ∣ b₁ ∧ (3 * (h - 1) < q ∨ 2 * h < q ∧ Nat.Coprime b₁ q)) := by
      rcases hq with hq | ⟨hq, hx | hx⟩
      · rcases not_and_or.mp hnd with h1 | h1
        · exact Or.inl ⟨h1, Or.inl hq⟩
        · exact Or.inr ⟨h1, Or.inl hq⟩
      · exact Or.inl ⟨hcnd (hcop1 ha hx), Or.inr ⟨hq, hcop1 ha hx⟩⟩
      · exact Or.inr ⟨hcnd (hcop1 hb hx), Or.inr ⟨hq, hcop1 hb hx⟩⟩
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact exists_sparse_shifts hk hqk hc h1 h2
    · rw [hswap]; exact exists_sparse_shifts hk hqk hc h1 h2
  obtain ⟨G'⟩ := G.toBlock.exists_placed hk t
  have himg : ({a₁, b₁} : Finset ℕ).image (h * ·) = {a, b} := by
    rw [Finset.image_insert, Finset.image_singleton, ← ha, ← hb]
  rw [himg] at G'
  refine ⟨_, ?_, ht, ⟨G'⟩⟩
  exact (card_placed_le hk _ t).trans (Nat.mul_le_mul_left _ Finset.card_le_four)

/-- **A block and a pair of index `h`.** Let `n = q m` with `q > 1`, `m ≥ 9`, and suppose that
`C_m(L)` has a local colouring with `|L|` classes and a last class on at most 4 vertices. Let
`h = gcd(n, a, b)` and `gcd(h, q) = 1`. If `q > 3 (h - 1)`, or if `q > 2 h` and one of `a, b` is
coprime to `q`, then `C_n(q L ∪ {a, b})` has ecd index `|L| + 3`.

**一つの組と、指数 `h` の部分群を生成する対。** `n = q m`、`q > 1`、`m ≥ 9` とし、`C_m(L)` に、
`|L|` 個の類と、4 点以下に収まる最後の類による局所的な彩色があるとする。`h = gcd(n, a, b)` が
`q` と互いに素だとする。`q > 3 (h - 1)` であるか、または `q > 2 h` で `a, b` の一方が `q` と互いに素
なら、`C_n(q L ∪ {a, b})` の ecd 指数は `|L| + 3` である。 -/
theorem ecdIndexEq_of_block_and_index_pair {n q m a b h : ℕ} (hn : n = q * m) (hq1 : 1 < q)
    (hm : 9 ≤ m) {L : Finset ℕ} {S : Finset (ZMod m)} (hS : S.card ≤ 4)
    (F : BlockColouring m L L.card S) (hab : a ≠ b) (hd : Disjoint (L.image (q * ·)) {a, b})
    (hJ : GoodJumps n (L.image (q * ·) ∪ {a, b})) (hh : h = Nat.gcd (Nat.gcd n a) b)
    (hc : Nat.Coprime h q)
    (hq : 3 * (h - 1) < q ∨ 2 * h < q ∧ (Nat.Coprime a q ∨ Nat.Coprime b q)) :
    EcdIndexEq (C n (L.image (q * ·) ∪ {a, b})) (L.card + 3) := by
  classical
  have hno : n % 2 = 1 := Nat.odd_iff.mp hJ.odd
  have hn9 : 9 ≤ n := hn ▸ hm.trans (Nat.le_mul_of_pos_left m (by lia))
  have : NeZero n := ⟨by lia⟩
  have : NeZero m := ⟨by lia⟩
  have ma : a ∈ L.image (q * ·) ∪ {a, b} := by simp
  have mb : b ∈ L.image (q * ·) ∪ {a, b} := by simp
  obtain ⟨A, -, ht, ⟨G⟩⟩ := exists_index_pair_colouring hn hq1 hm hno hab ⟨hJ.pos _ ma, hJ.lt _ ma⟩
    ⟨hJ.pos _ mb, hJ.lt _ mb⟩ hh hc hq
  exact ecdIndexEq_of_block_and_sparse hn F G rfl (Finset.card_pair hab) (fun r => by
    have := Nat.mul_le_mul (ht r) hS
    lia) hd hJ ⟨a, ma⟩

end EcdCirculants
