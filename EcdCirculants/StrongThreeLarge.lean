import EcdCirculants.DoubledPair
import EcdCirculants.LargeTwelve

/-!
# The property `AvoidsTwo` for six jumps and `n > 465`

`avoidsTwo_twelve_large`: for six connected jumps and odd `n > 465`, `n ≠ 945`, any two vertices can be
avoided by the last class.  The case distinction is that of `LargeTwelve.lean`; the last
class has fewer than `n / 2` vertices, except for four jumps in the subgroup of order 9 and a pair of
index 9, where `avoidsTwo_of_doubled_pair` is used.
-/

namespace EcdCirculants

/-- Three disjoint pairs of order greater than 32. -/
lemma pm_case_strong {n x₁ x₂ x₃ x₄ x₅ x₆ : ℕ} {J : Finset ℕ} (hJ : GoodJumps n J)
    (hnd : [x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (hJe : J = [x₁, x₂, x₃, x₄, x₅, x₆].toFinset)
    (h1 : 32 < n / Nat.gcd (Nat.gcd n x₁) x₂) (h2 : 32 < n / Nat.gcd (Nat.gcd n x₃) x₄)
    (h3 : 32 < n / Nat.gcd (Nat.gcd n x₅) x₆)
    (l1 : Nat.gcd (Nat.gcd n x₁) x₂ ≤ Nat.gcd (Nat.gcd n x₅) x₆)
    (l2 : Nat.gcd (Nat.gcd n x₃) x₄ ≤ Nat.gcd (Nat.gcd n x₅) x₆) : AvoidsTwo n J := by
  classical
  have hno : n % 2 = 1 := Nat.odd_iff.mp hJ.odd
  have : NeZero n := ⟨by lia⟩
  let a : ℕ → ℕ := fun i => if i = 0 then x₁ else if i = 1 then x₃ else x₅
  let b : ℕ → ℕ := fun i => if i = 0 then x₂ else if i = 1 then x₄ else x₆
  have hU : (Finset.range (2 + 1)).biUnion (fun i => ({a i, b i} : Finset ℕ)) = J := by
    rw [hJe]; ext y
    simp only [Finset.range_add_one, Finset.biUnion_insert, Finset.range_zero,
      Finset.biUnion_empty, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      List.mem_toFinset, List.mem_cons, List.not_mem_nil, a, b]
    norm_num
    clear * -; tauto
  have hcard : J.card = (2 + 1) * 2 := by
    rw [hJe, List.toFinset_card_of_nodup hnd]; rfl
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3⟩, ⟨d1, d2⟩, e1⟩ := hnd
  have hi3 : ∀ i, i = 0 ∨ i = 1 ∨ (i ≠ 0 ∧ i ≠ 1) := fun i => by lia
  have hp : ∀ x ∈ J, 0 < x ∧ 2 * x < n := fun x hx => ⟨hJ.pos x hx, hJ.lt x hx⟩
  have k : ∀ {g : ℕ}, 32 < n / g → 33 * g ≤ n := fun h =>
    (Nat.mul_le_mul_right _ h).trans (Nat.div_mul_le_self _ _)
  have k1 := k h1
  have k2 := k h2
  have k3 := k h3
  have pa : ∀ i, a i ∈ J := fun i => by
    rcases hi3 i with h | h | ⟨h, h'⟩ <;> rw [hJe] <;> simp [a, h] <;> simp [h']
  have pb : ∀ i, b i ∈ J := fun i => by
    rcases hi3 i with h | h | ⟨h, h'⟩ <;> rw [hJe] <;> simp [b, h] <;> simp [h']
  obtain ⟨S, hS, F⟩ := exists_pairs_colouring (n := n) (q := 2) hno a b
    (fun i => Nat.gcd (Nat.gcd n (a i)) (b i)) (fun _ => rfl)
    (fun i => by
      rcases hi3 i with h | h | ⟨h, h'⟩
      · simpa [a, b, h] using a1
      · simpa [a, b, h] using c1
      · simpa [a, b, h, h'] using e1)
    (fun i => hp _ (pa i)) (fun i => hp _ (pb i))
    (fun i hi j hj hij => by
      have key : ∀ i j, i < j → j < 3 → Disjoint ({a i, b i} : Finset ℕ) {a j, b j} := by
        intro i j hij hj
        obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
          (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by lia
        · exact pairs_disjoint a2 a3 b1 b2
        · exact pairs_disjoint a4 a5 b3 b4
        · exact pairs_disjoint c2 c3 d1 d2
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · exact key i j h hj
      · exact (key j i h hi).symm)
    (fun i => by
      rcases hi3 i with h | h | ⟨h, h'⟩
      · simpa [a, b, h] using l1
      · simpa [a, b, h] using l2
      · simp [a, b, h, h'])
    (fun i => by
      rcases hi3 i with h | h | ⟨h, h'⟩
      · simp only [a, b, h, if_true]; lia
      · simp only [a, b, h, if_true, one_ne_zero, if_false]; lia
      · simp only [a, b, h, h', if_false]; lia)
    (by simpa [a, b] using h3)
    (fun i hi => by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by lia
      · simp
      · simp only [Finset.sum_range_one, a, b, if_true, one_ne_zero, if_false]
        lia)
  rw [hU, ← hcard] at F
  obtain ⟨F⟩ := F
  refine avoidsTwo_of_card F ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, a, b, if_true, one_ne_zero, if_false,
    OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] at hS
  lia

/-- Three disjoint pairs of order greater than 32, in any order. -/
lemma pm_case_avoids {n x₁ x₂ x₃ x₄ x₅ x₆ : ℕ} {J : Finset ℕ} (hJ : GoodJumps n J)
    (hnd : [x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (hJe : J = [x₁, x₂, x₃, x₄, x₅, x₆].toFinset)
    (h1 : 32 < n / Nat.gcd (Nat.gcd n x₁) x₂) (h2 : 32 < n / Nat.gcd (Nat.gcd n x₃) x₄)
    (h3 : 32 < n / Nat.gcd (Nat.gcd n x₅) x₆) : AvoidsTwo n J := by
  -- the pair with the largest index comes last
  rcases Nat.le_total (Nat.gcd (Nat.gcd n x₁) x₂) (Nat.gcd (Nat.gcd n x₅) x₆) with l1 | l1
  · rcases Nat.le_total (Nat.gcd (Nat.gcd n x₃) x₄) (Nat.gcd (Nat.gcd n x₅) x₆) with l2 | l2
    · exact pm_case_strong hJ hnd hJe h1 h2 h3 l1 l2
    · have hp : [x₁, x₂, x₃, x₄, x₅, x₆].Perm [x₁, x₂, x₅, x₆, x₃, x₄] :=
        ((List.perm_append_comm (l₁ := [x₃, x₄]) (l₂ := [x₅, x₆])).cons x₂).cons x₁
      exact pm_case_strong hJ (hp.nodup_iff.mp hnd) (hJe.trans (List.toFinset_eq_of_perm _ _ hp))
        h1 h3 h2 (l1.trans l2) l2
  · rcases Nat.le_total (Nat.gcd (Nat.gcd n x₃) x₄) (Nat.gcd (Nat.gcd n x₁) x₂) with l2 | l2
    · have hp : [x₁, x₂, x₃, x₄, x₅, x₆].Perm [x₃, x₄, x₅, x₆, x₁, x₂] :=
        List.perm_append_comm (l₁ := [x₁, x₂]) (l₂ := [x₃, x₄, x₅, x₆])
      exact pm_case_strong hJ (hp.nodup_iff.mp hnd) (hJe.trans (List.toFinset_eq_of_perm _ _ hp))
        h2 h3 h1 l2 l1
    · have hp : [x₁, x₂, x₃, x₄, x₅, x₆].Perm [x₁, x₂, x₅, x₆, x₃, x₄] :=
        ((List.perm_append_comm (l₁ := [x₃, x₄]) (l₂ := [x₅, x₆])).cons x₂).cons x₁
      exact pm_case_strong hJ (hp.nodup_iff.mp hnd) (hJe.trans (List.toFinset_eq_of_perm _ _ hp))
        h1 h3 h2 l2 (l1.trans l2)

/-- **Two blocks, each with a last class on 4 vertices.** The blocks have indices `g ≤ g'`, the second
one has order `m' > 16`, and `8 (g + g') < n`. -/
theorem avoidsTwo_of_two_blocks {n g m g' m' : ℕ} [NeZero n] [NeZero m] [NeZero m'] (hn : n = g * m)
    (hn' : n = g' * m') {L L' : Finset ℕ} {S : Finset (ZMod m)} {S' : Finset (ZMod m')}
    (hS : S.card ≤ 4) (hS' : S'.card ≤ 4) (F : BlockColouring m L L.card S)
    (F' : BlockColouring m' L' L'.card S')
    (hd : Disjoint (L.image (g * ·)) (L'.image (g' * ·))) (hgg : g ≤ g') (h16 : 16 < m')
    (hsize : 8 * (g + g') < n) : AvoidsTwo n (L.image (g * ·) ∪ L'.image (g' * ·)) := by
  classical
  have hg : 0 < g := Nat.pos_of_ne_zero fun h => NeZero.ne n (by simp [hn, h])
  have hg' : 0 < g' := by lia
  obtain ⟨G⟩ := F.exists_placed hn fun _ => 0
  set A : Finset (ZMod n) := Finset.univ.filter fun w : ZMod n =>
    ((w.val / g : ℕ) : ZMod m) - (fun _ => 0 : ℕ → ZMod m) (w.val % g) ∈ S with hA
  have hAc : A.card ≤ g * 4 := (card_placed_le hn S fun _ => 0).trans (Nat.mul_le_mul_left _ hS)
  have hAr : ∀ r, (A.filter fun w => w.val % g' = r).card ≤ 4 := fun r => by
    refine le_trans (Finset.card_le_card_of_injOn (t := S)
      (fun w : ZMod n => ((w.val / g : ℕ) : ZMod m)) (fun w hw => ?_) ?_) hS
    · have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
      simpa using h1
    · intro w hw w' hw' he
      have r1 := (Finset.mem_filter.mp hw).2
      have r2 := (Finset.mem_filter.mp hw').2
      have hlt : ∀ u : ZMod n, u.val / g < m := fun u => Nat.div_lt_of_lt_mul (hn ▸ ZMod.val_lt u)
      have e1 : w.val / g = w'.val / g := by
        have := congrArg ZMod.val he
        simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt _)] using this
      apply ZMod.val_injective n
      have d1 := Nat.div_add_mod w.val g
      have d2 := Nat.div_add_mod w'.val g
      have l1 := Nat.mod_lt w.val hg
      have l2 := Nat.mod_lt w'.val hg
      rw [e1] at d1
      have hmod : w.val ≡ w'.val [MOD g'] := r1.trans r2.symm
      rcases Nat.le_total w.val w'.val with h | h
      · have := (Nat.modEq_iff_dvd' h).mp hmod
        have := Nat.eq_zero_of_dvd_of_lt this (by lia)
        lia
      · have := (Nat.modEq_iff_dvd' h).mp hmod.symm
        have := Nat.eq_zero_of_dvd_of_lt this (by lia)
        lia
  let T : ℕ → Finset (ZMod m') := fun r =>
    (A.filter fun w => w.val % g' = r).image fun w => ((w.val / g' : ℕ) : ZMod m')
  have hT : ∀ r, (T r).card * S'.card < m' := fun r => by
    have h1 : (T r).card ≤ 4 := Finset.card_image_le.trans (hAr r)
    exact lt_of_le_of_lt (Nat.mul_le_mul h1 hS') h16
  choose t ht using fun r => exists_translate_avoid (T r) S' (hT r)
  obtain ⟨G'⟩ := F'.exists_placed hn' t
  have H := G.union G' hd (by
    rw [Finset.disjoint_right]
    intro w hw hwA
    have hw := (Finset.mem_filter.mp hw).2
    refine ht (w.val % g') _ hw ?_
    rw [sub_add_cancel]
    exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hwA, rfl⟩, rfl⟩)
  have hcard : (L.image (g * ·) ∪ L'.image (g' * ·)).card = L.card + L'.card := by
    rw [Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective _ fun x y h => Nat.eq_of_mul_eq_mul_left hg h,
      Finset.card_image_of_injective _ fun x y h => Nat.eq_of_mul_eq_mul_left hg' h]
  rw [← hcard] at H
  refine avoidsTwo_of_card H ?_
  have h1 := Finset.card_union_le A (Finset.univ.filter fun w : ZMod n =>
    ((w.val / g' : ℕ) : ZMod m') - t (w.val % g') ∈ S')
  have h2 := (card_placed_le hn' S' t).trans (Nat.mul_le_mul_left g' hS')
  lia

/-- **Six jumps and `n > 465`.** For six connected jumps and odd `n > 465`, `n ≠ 945`, the last class of
a colouring can avoid any two vertices.

**6つのジャンプ、`n > 465`。** 奇数位数 `n > 465`（`n ≠ 945`）の連結な12正則の巡回グラフでは、どの
2頂点も、彩色の最後の類が通らないようにできる。 -/
theorem avoidsTwo_twelve_large {n : ℕ} {J : Finset ℕ} (hJ : GoodJumps n J) (hcard : J.card = 6)
    (hg : Nat.gcd n (J.gcd id) = 1) (hbig : 465 < n) (h945 : n ≠ 945) : AvoidsTwo n J := by
  classical
  have hn : 0 < n := by lia
  have hcon : ∀ t, t ∣ n → (∀ j ∈ J, t ∣ j) → t = 1 := fun t ht h =>
    Nat.dvd_one.mp (hg ▸ Nat.dvd_gcd ht (Finset.dvd_gcd fun j hj => h j hj))
  rcases twelve_split hJ hcard hcon (by lia) h945 with
    ⟨x₁, x₂, x₃, x₄, x₅, x₆, hnd, hJe, h1, h2, h3⟩ | ⟨x₁, x₂, y₁, y₂, y₃, y₄, hnd, hJe, hM⟩
  · rw [← pair_order hn] at h1 h2 h3
    exact pm_case_avoids hJ hnd hJe h1 h2 h3
  · obtain ⟨q, m, h, L, hm, -, hh, hcop, hhd, h9, hm31, hL, hcL, hU, hd, a1⟩ :=
      quad_split hJ hcon hnd hJe hM
    have hmo : m % 2 = 1 := Nat.odd_iff.mp ((Nat.odd_mul.mp (hm ▸ hJ.odd)).2)
    obtain ⟨S, hS, F⟩ := exists_quadColouring_le hmo h9 hm31 hL
      (block_bounds hm (hU.symm ▸ hJ)) hcL
    rw [← hL] at F
    obtain ⟨F⟩ := F
    have hhm : h ≤ m := Nat.le_of_dvd (by lia) hhd
    have hn' : h ∣ n := hhd.trans ⟨q, by rw [hm, mul_comm]⟩
    rw [← hU]
    have hqm : 465 < q * m := hm ▸ hbig
    have hno : n % 2 = 1 := Nat.odd_iff.mp hJ.odd
    have hqo : q % 2 = 1 := Nat.odd_iff.mp ((Nat.odd_mul.mp (hm ▸ hJ.odd)).1)
    rcases Nat.lt_or_ge 15 m with h15 | h15
    · -- both subgroups have order greater than 16
      have : NeZero n := ⟨hn.ne'⟩
      have : NeZero m := ⟨by lia⟩
      have hq16 : 16 ≤ q := by
        by_contra hlt
        have := Nat.mul_le_mul (show q ≤ 15 by lia) hm31
        lia
      have hsz : 8 * (q + h) < n := by
        obtain ⟨u, rfl⟩ : ∃ u, q = 16 + u := ⟨q - 16, by lia⟩
        obtain ⟨v, rfl⟩ : ∃ v, m = 17 + v := ⟨m - 17, by lia⟩
        have : (16 + u) * (17 + v) = 272 + 17 * u + 16 * v + u * v := by ring
        lia
      have hx : ∀ x ∈ ({x₁, x₂} : Finset ℕ), 0 < x ∧ 2 * x < n := fun x hx => by
        have : x ∈ J := hU ▸ Finset.mem_union_right _ hx
        exact ⟨hJ.pos _ this, hJ.lt _ this⟩
      have h16 : 16 < n / Nat.gcd (Nat.gcd n x₁) x₂ := by
        rw [← hh]
        by_contra hle
        have ho : n / h % 2 = 1 := Nat.odd_iff.mp (hJ.odd.of_dvd_nat (Nat.div_dvd_of_dvd hn'))
        have := Nat.mul_le_mul (show n / h ≤ 15 by lia) (hhm.trans hm31)
        rw [Nat.div_mul_cancel hn'] at this
        lia
      obtain ⟨g, k, a₁, b₁, hg, hgk, hk, e1, e2, hne, S', hS', ⟨F'⟩⟩ := exists_component hno a1
        (hx x₁ (by simp)).1 (hx x₁ (by simp)).2 (hx x₂ (by simp)).1 (hx x₂ (by simp)).2 h16
      have : NeZero k := ⟨by lia⟩
      have G' := F'.toBlock
      rw [← Finset.card_pair hne] at G'
      have himg : ({a₁, b₁} : Finset ℕ).image (g * ·) = {x₁, x₂} := by
        rw [Finset.image_insert, Finset.image_singleton, ← e1, ← e2]
      have hgh : g = h := hg.trans hh.symm
      rcases Nat.le_total q g with hle | hle
      · have := avoidsTwo_of_two_blocks hm hgk hS hS' F G' (by rw [himg]; exact hd) hle hk
          (by rw [hgh]; exact hsz)
        rwa [himg] at this
      · have := avoidsTwo_of_two_blocks hgk hm hS' hS G' F (by rw [himg]; exact hd.symm) hle
          (by lia) (by rw [hgh, add_comm]; exact hsz)
        rwa [himg, Finset.union_comm] at this
    · have hq31 : 31 < q := by
        by_contra hle
        have := Nat.mul_le_mul (not_lt.mp hle) h15
        lia
      by_cases h99 : m = 9 ∧ h = 9
      · obtain ⟨rfl, rfl⟩ := h99
        have hq52 : 52 < q := by lia
        have hx1 : x₁ ∈ J := hU ▸ Finset.mem_union_right _ (by simp)
        have hx2 : x₂ ∈ J := hU ▸ Finset.mem_union_right _ (by simp)
        have p1 := hJ.pos _ hx1
        have p2 := hJ.pos _ hx2
        have t1 := hJ.lt _ hx1
        have t2 := hJ.lt _ hx2
        have d1 : 9 ∣ x₁ := hh ▸ (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
        have d2 : 9 ∣ x₂ := hh ▸ Nat.gcd_dvd_right _ _
        have big : ∀ x, 9 ∣ x → q ∣ x → n ∣ x := fun x h1 h2 => by
          rw [hm]; exact hcop.symm.mul_dvd_of_dvd_of_dvd h2 h1
        have small : ∀ x, 0 < x → x < n → ¬ n ∣ x := fun x h1 h2 h3 =>
          absurd (Nat.le_of_dvd h1 h3) h2.not_ge
        have hL9 : AvoidsTwo 9 L := by
          refine strongFor_two 9 L ⟨by decide, fun l hl => ?_, fun l hl => ?_⟩ hL ?_ (by norm_num)
          · exact (block_bounds hm (hU.symm ▸ hJ) l hl).1
          · exact (block_bounds hm (hU.symm ▸ hJ) l hl).2
          · exact hcL _ (Nat.gcd_dvd_left _ _) fun l hl =>
              (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd (f := id) hl)
        refine avoidsTwo_of_doubled_pair (e := 5) hm hL9 a1 hd (hU.symm ▸ hJ) hh hcop
          ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by lia))
          (fun h => small _ p1 (by lia) (big _ d1 h)) (fun h => small _ p2 (by lia) (big _ d2 h))
          (fun h => small _ (by lia) (by lia) (big _ (dvd_add d1 d2) h)) (fun h => a1 ?_)
          (by norm_num) (by lia) (by lia)
        have hmod : x₁ ≡ x₂ [MOD n] := by
          rw [hm]
          refine (Nat.modEq_and_modEq_iff_modEq_mul hcop.symm).mp ⟨h, ?_⟩
          exact (Nat.modEq_zero_iff_dvd.mpr d1).trans (Nat.modEq_zero_iff_dvd.mpr d2).symm
        exact Nat.ModEq.eq_of_lt_of_lt hmod (by lia) (by lia)
      have hsz : 8 * (q + h) < n := by
        have hm' : m = 9 ∨ m = 11 ∨ m = 13 ∨ m = 15 := by lia
        rcases hm' with rfl | rfl | rfl | rfl
        · have : h ≤ 3 := by
            have h9' : h ≠ 9 := fun h => h99 ⟨rfl, h⟩
            interval_cases h <;> lia
          lia
        · lia
        · lia
        · lia
      have hqh : 3 * (h - 1) < q ∨ 2 * h < q ∧ (Nat.Coprime x₁ q ∨ Nat.Coprime x₂ q) := by
        by_cases h3 : 3 * (h - 1) < q
        · exact Or.inl h3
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
          interval_cases q <;>
            first | (left; rfl) | (right; rfl) | exact absurd hcop (by decide) | lia
        have hp : q.Prime := by rcases hq with rfl | rfl <;> decide +kernel
        refine Or.inr ⟨by lia, ?_⟩
        by_contra hcon'
        rw [not_or, Nat.coprime_comm, hp.coprime_iff_not_dvd, not_not, Nat.coprime_comm (n := x₂),
          hp.coprime_iff_not_dvd, not_not] at hcon'
        have hqd : q ∣ 15 := by
          rw [hh]; exact Nat.dvd_gcd (Nat.dvd_gcd ⟨m, hm⟩ hcon'.1) hcon'.2
        have := Nat.le_of_dvd (by norm_num) hqd
        lia
      exact avoidsTwo_of_block_and_index_pair hm (by lia) h9 hS F a1 hd (hU.symm ▸ hJ) hh hcop hqh hsz

end EcdCirculants
