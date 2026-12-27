import EcdCirculants.StrongTwoMain

/-!
# A pair whose 4-cycles are doubled modulo `q`

The `h` 4-cycles of a pair of index `h`, `gcd(h, q) = 1`, are placed two by two on the same residue
classes modulo `q`.  Every residue class then contains at most two vertices, and only `4 e` classes
are met, `h ≤ 2 e`.  With a block in the subgroup of order `n / q` that has the property `AvoidsTwo`,
this gives `avoidsTwo_of_doubled_pair`.
-/

namespace EcdCirculants

/-- `e` disjoint translates of `T`, counted with the differences of `T`. -/
lemma exists_offsets_sub {K : ℕ} [NeZero K] (T : Finset (ZMod K)) (e : ℕ)
    (h : (e - 1) * ((T ×ˢ T).image fun y => y.2 - y.1).card < K) :
    ∃ c : ℕ → ZMod K, ∀ j < e, ∀ j' < e, ∀ x ∈ T, ∀ x' ∈ T, c j + x = c j' + x' → j = j' := by
  classical
  suffices H : ∀ k ≤ e, ∃ c : ℕ → ZMod K, ∀ j < k, ∀ j' < j, ∀ x ∈ T, ∀ x' ∈ T,
      c j + x ≠ c j' + x' by
    obtain ⟨c, hc⟩ := H e le_rfl
    refine ⟨c, fun j hj j' hj' x hx x' hx' he => ?_⟩
    rcases Nat.lt_trichotomy j j' with hlt | heq | hlt
    · exact absurd he.symm (hc j' hj' j hlt x' hx' x hx)
    · exact heq
    · exact absurd he (hc j hj j' hlt x hx x' hx')
  intro k
  induction k with
  | zero => exact fun _ => ⟨fun _ => 0, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk
    obtain ⟨c, hc⟩ := ih (by lia)
    set D := (T ×ˢ T).image fun y : ZMod K × ZMod K => y.2 - y.1 with hD
    let B : Finset (ZMod K) := (Finset.range k).biUnion fun j' => D.image fun z => c j' + z
    have hB : B.card < K := by
      have h1 : B.card ≤ k * D.card := by
        have := Finset.card_biUnion_le_card_mul (Finset.range k)
          (fun j' => D.image fun z => c j' + z) D.card fun j' _ => Finset.card_image_le
        simpa using this
      exact h1.trans_lt (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by lia)) h)
    obtain ⟨t, ht⟩ := exists_free B hB
    refine ⟨Function.update c k t, fun j hj j' hj' x hx x' hx' he => ?_⟩
    rw [Function.update_of_ne (by lia : j' ≠ k)] at he
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [Function.update_of_ne hj.ne] at he
      exact hc j hj j' hj' x hx x' hx' he
    · rw [Function.update_self] at he
      exact ht (Finset.mem_biUnion.mpr ⟨j', Finset.mem_range.mpr hj', Finset.mem_image.mpr
        ⟨x' - x, Finset.mem_image.mpr ⟨(x, x'), Finset.mem_product.mpr ⟨hx, hx'⟩, rfl⟩,
          by linear_combination -he⟩⟩)

/-- The set of differences of four elements has at most 13 elements. -/
lemma card_sub_four_le {K : ℕ} (a b c d : ZMod K) :
    ((({a, b, c, d} : Finset (ZMod K)) ×ˢ {a, b, c, d}).image fun y => y.2 - y.1).card ≤ 13 := by
  classical
  have : ((({a, b, c, d} : Finset (ZMod K)) ×ˢ {a, b, c, d}).image fun y => y.2 - y.1) ⊆
      {0, b - a, c - a, d - a, a - b, c - b, d - b, a - c, b - c, d - c, a - d, b - d, c - d} := by
    intro z hz
    obtain ⟨⟨u, v⟩, h, rfl⟩ := Finset.mem_image.mp hz
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at h ⊢
    rcases h with ⟨rfl | rfl | rfl | rfl, rfl | rfl | rfl | rfl⟩ <;> simp
  refine (Finset.card_le_card this).trans ?_
  iterate 12 refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  exact (Finset.card_singleton _).le

/-- **A block with the property `AvoidsTwo` and a pair of index `h`, doubled.** Let `n = q m`, let `C_m(L)`
have the property `AvoidsTwo`, and let the pair `a, b` have index `h` with `gcd(h, q) = 1` and
`h ≤ 2 e`, where `13 (e - 1) < q` and `8 e < q`. If none of `a`, `b`, `a + b`, `a - b` is divisible by
`q`, the set of all jumps has the property `AvoidsTwo`. -/
theorem avoidsTwo_of_doubled_pair {n q m a b h e : ℕ} (hn : n = q * m) {L : Finset ℕ}
    (hL : AvoidsTwo m L) (hab : a ≠ b) (hd : Disjoint (L.image (q * ·)) {a, b})
    (hJ : GoodJumps n (L.image (q * ·) ∪ {a, b})) (hh : h = Nat.gcd (Nat.gcd n a) b)
    (hc : Nat.Coprime h q) (h7 : 7 ≤ n / h) (qa : ¬ q ∣ a) (qb : ¬ q ∣ b) (qs : ¬ q ∣ a + b)
    (qd : ¬ a ≡ b [MOD q]) (he : h ≤ 2 * e) (h13 : (e - 1) * 13 < q) (h8 : 8 * e < q) :
    AvoidsTwo n (L.image (q * ·) ∪ {a, b}) := by
  classical
  have hno : n % 2 = 1 := Nat.odd_iff.mp hJ.odd
  have : NeZero n := ⟨by lia⟩
  have hq : 0 < q := by lia
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero m := ⟨fun h => NeZero.ne n (by simp [hn, h])⟩
  have hqn : q ∣ n := ⟨m, hn⟩
  have ma : a ∈ L.image (q * ·) ∪ {a, b} := by simp
  have mb : b ∈ L.image (q * ·) ∪ {a, b} := by simp
  let T : Finset (ZMod q) := {0, (a : ZMod q), ((a + b : ℕ) : ZMod q), (b : ZMod q)}
  have hTm : ∀ x ∈ sqPts a b, (x : ZMod q) ∈ T := by
    intro x hx
    simp only [sqPts, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [T]
  obtain ⟨c, hcT⟩ := exists_offsets_sub T e
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_sub_four_le _ _ _ _)) h13)
  choose t ht using fun u => exists_step (h := h) (q := q) (u := u) (ρ := (c (u / 2)).val) hq (by
    rw [show Nat.gcd h q = 1 from hc]; exact Nat.modEq_one)
  let Q : Finset ℕ := (Finset.range h).biUnion fun u => sqAt n (u + h * t u) a b
  obtain ⟨G⟩ := exists_placed_pair hno hab (hJ.pos _ ma) (hJ.lt _ ma) (hJ.pos _ mb) (hJ.lt _ mb)
    (hh ▸ h7) t (Q := Q) (by
      rw [← hh]
      exact fun u hu x hx => Finset.mem_biUnion.mpr ⟨u, Finset.mem_range.mpr hu, hx⟩)
  rw [← Finset.card_pair hab] at G
  have hform : ∀ w : ZMod n, w.val ∈ Q → ∃ u < h, ∃ x ∈ sqPts a b,
      w.val = (u + h * t u + x) % n := by
    intro w hw
    obtain ⟨u, hu, hw⟩ := Finset.mem_biUnion.mp hw
    refine ⟨u, Finset.mem_range.mp hu, ?_⟩
    simp only [sqAt, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with hw | hw | hw | hw
    exacts [⟨0, by simp [sqPts], hw⟩, ⟨a, by simp [sqPts], hw⟩, ⟨a + b, by simp [sqPts], hw⟩,
      ⟨b, by simp [sqPts], hw⟩]
  have hres : ∀ w : ZMod n, ∀ u x, w.val = (u + h * t u + x) % n →
      ((w.val : ℕ) : ZMod q) = c (u / 2) + x := by
    intro w u x e1
    have h1 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (ht u)
    rw [ZMod.natCast_zmod_val] at h1
    rw [e1, ← h1, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ hqn]
  refine avoidsTwo_of_sparse (q := q) hn hL G hd (fun r => ?_)
    ((Finset.range e).biUnion fun j => T.image fun x => c j + x) (fun w hw => ?_) ?_
  · by_cases hex : ∃ w : ZMod n, w.val ∈ Q ∧ w.val % q = r
    · obtain ⟨w₀, hw₀, hr₀⟩ := hex
      obtain ⟨u₀, hu₀, x₀, hx₀, e₀⟩ := hform w₀ hw₀
      let P : ℕ → ZMod n := fun u => ((u + h * t u + x₀ : ℕ) : ZMod n)
      refine ⟨P (2 * (u₀ / 2)), P (2 * (u₀ / 2) + 1), fun w hw hr => ?_⟩
      obtain ⟨u, hu, x, hx, e1⟩ := hform w (Finset.mem_filter.mp hw).2
      have h1 : ((w.val : ℕ) : ZMod q) = ((w₀.val : ℕ) : ZMod q) := by
        rw [ZMod.natCast_eq_natCast_iff', hr, hr₀]
      rw [hres w u x e1, hres w₀ u₀ x₀ e₀] at h1
      have hj := hcT _ (by lia) _ (by lia) _ (hTm x hx) _ (hTm x₀ hx₀) h1
      rw [hj, add_right_inj] at h1
      obtain rfl := sqPts_inj qa qb qs qd x hx x₀ hx₀ ((ZMod.natCast_eq_natCast_iff _ _ _).mp h1)
      have hw' : w = P u := by
        rw [← ZMod.natCast_zmod_val w, e1, ZMod.natCast_mod]
      rcases Nat.mod_two_eq_zero_or_one u with h2 | h2
      · left; rw [hw']; congr 1; lia
      · right; rw [hw']; congr 1; lia
    · exact ⟨0, 0, fun w hw hr => absurd ⟨w, (Finset.mem_filter.mp hw).2, hr⟩ hex⟩
  · obtain ⟨u, hu, x, hx, e1⟩ := hform w (Finset.mem_filter.mp hw).2
    rw [hres w u x e1]
    exact Finset.mem_biUnion.mpr ⟨u / 2, Finset.mem_range.mpr (by lia),
      Finset.mem_image.mpr ⟨_, hTm x hx, rfl⟩⟩
  · have := Finset.card_biUnion_le_card_mul (Finset.range e) (fun j => T.image fun x => c j + x) 4
      fun j _ => Finset.card_image_le.trans Finset.card_le_four
    rw [Finset.card_range] at this
    lia

end EcdCirculants
