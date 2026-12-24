import EcdCirculants.BlockSmall

/-!
# A block in a small subgroup and a pair of index `h`

`n = q m`, the block lies in the subgroup of order `m`, and the pair `a, b` generates the subgroup
of index `h = gcd(n, a, b)`, where `gcd(q, h) = 1`.  Each of the `h` cosets of the pair gets one
4-cycle.  If `q > 16 (h - 1)`, the 4-cycles can be translated so that different ones meet different
residue classes modulo `q` (`exists_separated`).  Every residue class then contains at most two
vertices of the last class of the pair, as in the case `h = 1`.
-/

namespace EcdCirculants

/-- Shifts `s v`, `v < h`, for which the sets `v + h (s v + T)` in `ℤ_q` are pairwise disjoint. -/
lemma exists_separated {q h : ℕ} [NeZero q] (hc : Nat.Coprime h q) (T : Finset (ZMod q))
    (hT : T.card * T.card * (h - 1) < q) :
    ∃ s : ℕ → ZMod q, ∀ v < h, ∀ v' < h, ∀ z ∈ T, ∀ z' ∈ T,
      (v : ZMod q) + h * (s v + z) = v' + h * (s v' + z') → v = v' := by
  classical
  have hu : (h : ZMod q) * (h : ZMod q)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one h hc
  have key : ∀ k ≤ h, ∃ s : ℕ → ZMod q, ∀ v < k, ∀ v' < v, ∀ z ∈ T, ∀ z' ∈ T,
      (v : ZMod q) + h * (s v + z) ≠ v' + h * (s v' + z') := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨fun _ => 0, fun v hv => absurd hv (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨s, hs⟩ := ih (by lia)
      let B : Finset (ZMod q) := (Finset.range k).biUnion fun v' => (T ×ˢ T).image fun p =>
        (h : ZMod q)⁻¹ * ((v' : ZMod q) - k) + s v' + p.2 - p.1
      have hB : B.card < q := by
        refine lt_of_le_of_lt ?_ hT
        calc B.card ≤ (Finset.range k).card * (T.card * T.card) :=
              Finset.card_biUnion_le_card_mul _ _ _ fun v' _ =>
                Finset.card_image_le.trans (Finset.card_product _ _).le
          _ ≤ T.card * T.card * (h - 1) := by
              rw [Finset.card_range, mul_comm]
              exact Nat.mul_le_mul_left _ (by lia)
      obtain ⟨t, ht⟩ := exists_free B hB
      refine ⟨Function.update s k t, fun v hv v' hv' z hz z' hz' he => ?_⟩
      rw [Function.update_of_ne (by lia : v' ≠ k)] at he
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | rfl
      · rw [Function.update_of_ne hv.ne] at he
        exact hs v hv v' hv' z hz z' hz' he
      · rw [Function.update_self] at he
        refine ht (Finset.mem_biUnion.mpr ⟨v', Finset.mem_range.mpr hv',
          Finset.mem_image.mpr ⟨(z, z'), Finset.mem_product.mpr ⟨hz, hz'⟩, ?_⟩⟩)
        linear_combination (-(h : ZMod q)⁻¹) * he + (t + z - s v' - z') * hu
  obtain ⟨s, hs⟩ := key h le_rfl
  refine ⟨s, fun v hv v' hv' z hz z' hz' he => ?_⟩
  rcases Nat.lt_trichotomy v v' with hlt | heq | hlt
  · exact absurd he.symm (hs v' hv' v hlt z' hz' z hz)
  · exact heq
  · exact absurd he (hs v hv v' hlt z hz z' hz')

/-- Copies of the 4-cycle `0, a, a + b, b` of `C_k(a, b)` in the `h` cosets of `ℤ_n`, `n = h k`, at
most two vertices in every residue class modulo `q`. -/
lemma exists_sparse_shifts {n h k q a b : ℕ} [NeZero n] [NeZero k] [NeZero q] (hn : n = h * k)
    (hqk : q ∣ k) (hc : Nat.Coprime h q) (hab : ¬ (q ∣ a ∧ q ∣ b)) (hq : 16 * (h - 1) < q) :
    ∃ t : ℕ → ZMod k, ∀ r, ((Finset.univ.filter fun w : ZMod n =>
      ((w.val / h : ℕ) : ZMod k) - t (w.val % h) ∈
        ({0, (a : ZMod k), (a : ZMod k) + b, (b : ZMod k)} : Finset (ZMod k))).filter
          fun w => w.val % q = r).card ≤ 2 := by
  classical
  set T : Finset (ZMod k) := {0, (a : ZMod k), (a : ZMod k) + b, (b : ZMod k)}
  have hh : 0 < h := Nat.pos_of_ne_zero fun h0 => NeZero.ne n (by simp [hn, h0])
  let ψ := ZMod.castHom hqk (ZMod q)
  have hT4 : (T.image ψ).card ≤ 4 := Finset.card_image_le.trans Finset.card_le_four
  obtain ⟨s, hs⟩ := exists_separated hc (T.image ψ)
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul hT4 hT4)).trans_lt hq)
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
  have hsame : ∀ w ∈ W, ∀ w' ∈ W, w.val % h = w'.val % h := fun w hw w' hw' =>
    hs _ (Nat.mod_lt _ hh) _ (Nat.mod_lt _ hh) _ (Finset.mem_image_of_mem _ (hζ w hw)) _
      (Finset.mem_image_of_mem _ (hζ w' hw')) ((hval w hw).symm.trans (hval w' hw'))
  rcases W.eq_empty_or_nonempty with he | ⟨w₀, hw₀⟩
  · rw [he]; simp
  · refine (Finset.card_le_card_of_injOn ζ (t := T.filter fun z => z.val % q = (ζ w₀).val % q)
      (fun w hw => ?_) ?_).trans (square_coset_card hqk hab _)
    · refine Finset.mem_filter.mpr ⟨hζ w hw, ?_⟩
      have h1 := (hval w hw).symm.trans (hval w₀ hw₀)
      rw [hsame w hw w₀ hw₀] at h1
      have hu : (h : ZMod q)⁻¹ * (h : ZMod q) = 1 := by
        rw [mul_comm]; exact ZMod.coe_mul_inv_eq_one h hc
      have h2 : ψ (ζ w) = ψ (ζ w₀) := by
        linear_combination (h : ZMod q)⁻¹ * h1 - (ψ (ζ w) - ψ (ζ w₀)) * hu
      have h3 : ∀ z : ZMod k, ψ z = ((z.val : ℕ) : ZMod q) := fun z => by
        conv_lhs => rw [← ZMod.natCast_zmod_val z]
        exact map_natCast ψ _
      rw [h3, h3] at h2
      exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h2
    · intro w hw w' hw' he
      have hv := hsame w hw w' hw'
      simp only [ζ, hv, sub_left_inj] at he
      have hlt : ∀ u : ZMod n, u.val / h < k := fun u =>
        Nat.div_lt_of_lt_mul (hn ▸ ZMod.val_lt u)
      have h1 : w.val / h = w'.val / h := by
        have := congrArg ZMod.val he
        simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt _)] using this
      apply ZMod.val_injective n
      rw [← Nat.mod_add_div w.val h, ← Nat.mod_add_div w'.val h, h1, hv]

/-- **A block and a pair of index `h`.** Let `n = q m` with `q > 1`, `m ≥ 9`, and suppose that
`C_m(L)` has a local colouring with `|L|` classes and a last class on at most 4 vertices. Let
`h = gcd(n, a, b)`, `gcd(h, q) = 1` and `q > 16 (h - 1)`. Then `C_n(q L ∪ {a, b})` has ecd index
`|L| + 3`.

**一つの組と、指数 `h` の部分群を生成する対。** `n = q m`、`q > 1`、`m ≥ 9` とし、`C_m(L)` に、
`|L|` 個の類と、4 点以下に収まる最後の類による局所的な彩色があるとする。`h = gcd(n, a, b)` が
`q` と互いに素で `q > 16 (h - 1)` なら、`C_n(q L ∪ {a, b})` の ecd 指数は `|L| + 3` である。 -/
theorem ecdIndexEq_of_block_and_index_pair {n q m a b h : ℕ} (hn : n = q * m) (hq1 : 1 < q)
    (hm : 9 ≤ m) {L : Finset ℕ} {S : Finset (ZMod m)} (hS : S.card ≤ 4)
    (F : BlockColouring m L L.card S) (hab : a ≠ b) (hd : Disjoint (L.image (q * ·)) {a, b})
    (hJ : GoodJumps n (L.image (q * ·) ∪ {a, b})) (hh : h = Nat.gcd (Nat.gcd n a) b)
    (hc : Nat.Coprime h q) (hq : 16 * (h - 1) < q) :
    EcdIndexEq (C n (L.image (q * ·) ∪ {a, b})) (L.card + 3) := by
  classical
  have hno : n % 2 = 1 := Nat.odd_iff.mp hJ.odd
  have hn9 : 9 ≤ n := hn ▸ hm.trans (Nat.le_mul_of_pos_left m (by lia))
  have : NeZero n := ⟨by lia⟩
  have : NeZero m := ⟨by lia⟩
  have : NeZero q := ⟨by lia⟩
  have ma : a ∈ L.image (q * ·) ∪ {a, b} := by simp
  have mb : b ∈ L.image (q * ·) ∪ {a, b} := by simp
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
    · lia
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
  obtain ⟨G⟩ := exists_squareColouring hko hk7 hab₁ (Nat.pos_of_mul_pos_left (ha ▸ hJ.pos _ ma))
    (hlt _ (ha ▸ hJ.lt _ ma)) (Nat.pos_of_mul_pos_left (hb ▸ hJ.pos _ mb))
    (hlt _ (hb ▸ hJ.lt _ mb)) hcon
  have hnd : ¬ (q ∣ a₁ ∧ q ∣ b₁) := fun hd => by
    have := Nat.dvd_gcd (Nat.dvd_gcd hqk hd.1) hd.2
    rw [hcon, Nat.dvd_one] at this
    lia
  obtain ⟨t, ht⟩ := exists_sparse_shifts hk hqk hc hnd hq
  obtain ⟨G'⟩ := G.toBlock.exists_placed hk t
  have himg : ({a₁, b₁} : Finset ℕ).image (h * ·) = {a, b} := by
    rw [Finset.image_insert, Finset.image_singleton, ← ha, ← hb]
  rw [himg] at G'
  exact ecdIndexEq_of_block_and_sparse hn F G' rfl (Finset.card_pair hab) (fun r => by
    have := Nat.mul_le_mul (ht r) hS
    lia) hd hJ ⟨a, ma⟩

end EcdCirculants
