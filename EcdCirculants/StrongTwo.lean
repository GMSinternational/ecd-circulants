import EcdCirculants.QuadCheck
import EcdCirculants.QuadMain
import EcdCirculants.EightRegular

/-!
# The property `AvoidsTwo` for four jumps

`strongFor_two`: for every connected set of four jumps and odd `n`, any two vertices can be avoided by
the last class of a colouring.

* `n ≤ 31`: the tables of `QuadMain.lean`, with a last class on 4 vertices.
* `n = 33, 39, 45`, and `n = 75` in part: two pairs placed by first fit, checked by the kernel.
* Two pairs of order greater than 16: `avoidsTwo_of_two_large_pairs`.
* Three jumps in a subgroup of order at most 15: two of them generate the subgroup; the third one
  and the fourth jump form a sparse pair (`avoidsTwo_of_triple`).
-/

namespace EcdCirculants

/-- Two jumps `x, y` that generate the subgroup of order `m ≥ 7`, a third jump `z` in this subgroup, and
a jump `a` such that `z, a` generate everything. -/
theorem avoidsTwo_of_triple {n q m x y z a : ℕ} (hn : n = q * m) (hq5 : 5 ≤ q) (hm : 7 ≤ m)
    (hJ : GoodJumps n ({x, y} ∪ {z, a})) (hxy : x ≠ y) (hza : z ≠ a)
    (hd : Disjoint ({x, y} : Finset ℕ) {z, a}) (hx : q ∣ x) (hy : q ∣ y) (hz : q ∣ z)
    (hgen : Nat.gcd (Nat.gcd n x) y = q) (hcon : Nat.gcd (Nat.gcd n z) a = 1) :
    AvoidsTwo n ({x, y} ∪ {z, a}) := by
  classical
  have hno : n % 2 = 1 := Nat.odd_iff.mp hJ.odd
  have : NeZero n := ⟨by lia⟩
  have : NeZero m := ⟨by lia⟩
  have hp : ∀ w ∈ ({x, y} ∪ {z, a} : Finset ℕ), 0 < w ∧ 2 * w < n := fun w hw =>
    ⟨hJ.pos w hw, hJ.lt w hw⟩
  obtain ⟨x₀, rfl⟩ := hx
  obtain ⟨y₀, rfl⟩ := hy
  have hq0 : 0 < q := by lia
  have himg : ({x₀, y₀} : Finset ℕ).image (q * ·) = {q * x₀, q * y₀} := by
    rw [Finset.image_insert, Finset.image_singleton]
  have hlt : ∀ w, 0 < q * w ∧ 2 * (q * w) < n → 0 < w ∧ 2 * w < m := fun w hw => by
    refine ⟨Nat.pos_of_mul_pos_left hw.1, ?_⟩
    have := hw.2
    rw [hn, show 2 * (q * w) = q * (2 * w) by ring] at this
    exact Nat.lt_of_mul_lt_mul_left this
  have px := hlt x₀ (hp _ (by simp))
  have py := hlt y₀ (hp _ (by simp))
  have hne : x₀ ≠ y₀ := fun h => hxy (by rw [h])
  have hL : AvoidsTwo m {x₀, y₀} := by
    refine strongFor_one m _ ⟨?_, ?_, ?_⟩ (Finset.card_pair hne) ?_ (by lia)
    · have := hJ.odd; rw [hn] at this; exact (Nat.odd_mul.mp this).2
    · intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      exacts [px.1, py.1]
    · intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      exacts [px.2, py.2]
    · set g := Nat.gcd m (({x₀, y₀} : Finset ℕ).gcd id) with hg
      have g1 : g ∣ m := Nat.gcd_dvd_left _ _
      have g2 : g ∣ ({x₀, y₀} : Finset ℕ).gcd id := Nat.gcd_dvd_right _ _
      have g3 : g ∣ x₀ := g2.trans (Finset.gcd_dvd (f := id) (by simp))
      have g4 : g ∣ y₀ := g2.trans (Finset.gcd_dvd (f := id) (by simp))
      have g5 : q * g ∣ q * 1 := by
        rw [mul_one]
        conv_rhs => rw [← hgen]
        exact Nat.dvd_gcd (Nat.dvd_gcd (hn ▸ Nat.mul_dvd_mul_left q g1)
          (Nat.mul_dvd_mul_left q g3)) (Nat.mul_dvd_mul_left q g4)
      exact Nat.dvd_one.mp (Nat.dvd_of_mul_dvd_mul_left hq0 g5)
  have pz := hp z (by simp)
  have pa := hp a (by simp)
  have hqn : q ∣ n := ⟨m, hn⟩
  have hqa : ¬ q ∣ a := fun h => by
    have := Nat.dvd_gcd (Nat.dvd_gcd hqn hz) h
    rw [hcon, Nat.dvd_one] at this
    lia
  let Q : Finset ℕ := sqAt n 0 z a
  obtain ⟨G⟩ := exists_placed_pair hno hza pz.1 pz.2 pa.1 pa.2
    (by rw [hcon, Nat.div_one, hn]; exact hm.trans (Nat.le_mul_of_pos_left m hq0)) (fun _ => 0) (Q := Q) (by
      intro u hu w hw
      rw [hcon] at hu
      obtain rfl : u = 0 := by lia
      simpa [Q] using hw)
  rw [← Finset.card_pair hza] at G
  have hform : ∀ w : ZMod n, w.val ∈ Q → ∃ v ∈ sqPts z a, w.val = v % n := by
    intro w hw
    simp only [Q, sqAt, Finset.mem_insert, Finset.mem_singleton, zero_add] at hw
    rcases hw with hw | hw | hw | hw
    exacts [⟨0, by simp [sqPts], hw⟩, ⟨z, by simp [sqPts], hw⟩, ⟨z + a, by simp [sqPts], hw⟩,
      ⟨a, by simp [sqPts], hw⟩]
  have := avoidsTwo_of_sparse (q := q) hn hL G (by rw [himg]; exact hd) (fun r => by
      obtain ⟨u, v, huv⟩ := sqPts_two (q := q) (a := z) (b := a) (fun h => hqa h.2) r
      refine ⟨(u : ZMod n), (v : ZMod n), fun w hw hr => ?_⟩
      obtain ⟨s, hs, e⟩ := hform w (Finset.mem_filter.mp hw).2
      have hw' : w = (s : ZMod n) := by rw [← ZMod.natCast_zmod_val w, e, ZMod.natCast_mod]
      have hsr : s ≡ r [MOD q] := by
        have h1 : s % q = r := by rw [← hr, e, Nat.mod_mod_of_dvd _ hqn]
        rw [← h1]; exact (Nat.mod_modEq _ _).symm
      rcases huv s hs hsr with rfl | rfl
      · exact Or.inl hw'
      · exact Or.inr hw')
    {0, (a : ZMod q)} (fun w hw => by
      obtain ⟨s, hs, e⟩ := hform w (Finset.mem_filter.mp hw).2
      have h1 : ((w.val : ℕ) : ZMod q) = (s : ZMod q) := by
        rw [e, ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ hqn]
      have hz0 : (z : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff z q).mpr hz
      rw [h1]
      simp only [sqPts, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
      rcases hs with rfl | rfl | rfl | rfl
      · left; simp
      · left; exact hz0
      · right; rw [Nat.cast_add, hz0, zero_add]
      · right; rfl)
    (lt_of_le_of_lt (Nat.mul_le_mul_left 2 Finset.card_le_two) (by lia))
  rwa [himg] at this

/-! ### Three jumps in a subgroup of order at most 15 -/

/-- The table for `triple_choice`. -/
def tripleTable : Bool :=
  [7, 9, 11, 13, 15].all fun m => (List.range 16).all fun d => !(Nat.beq (m % d) 0) ||
    (List.range (m / 2 + 1)).all fun x => (List.range (m / 2 + 1)).all fun y =>
    (List.range (m / 2 + 1)).all fun z =>
      !decide (0 < x ∧ 0 < y ∧ 0 < z ∧ 2 * x < m ∧ 2 * y < m ∧ 2 * z < m ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ d ∣ m) || (decide (Nat.gcd (Nat.gcd m x) y = 1 ∧ Nat.gcd (Nat.gcd m z) d = 1) ||
        (decide (Nat.gcd (Nat.gcd m x) z = 1 ∧ Nat.gcd (Nat.gcd m y) d = 1) ||
        (decide (Nat.gcd (Nat.gcd m y) z = 1 ∧ Nat.gcd (Nat.gcd m x) d = 1) ||
        decide (m = 15 ∧ 3 ∣ d ∧ ((x = 3 ∧ y = 6) ∨ (x = 6 ∧ y = 3) ∨ (x = 3 ∧ z = 6) ∨
          (x = 6 ∧ z = 3) ∨ (y = 3 ∧ z = 6) ∨ (y = 6 ∧ z = 3))))))

lemma tripleTable_ok : tripleTable = true := by decide +kernel

/-- Which two of three jumps generate the subgroup. -/
lemma triple_choice {m x y z d : ℕ} (hm : m ∈ [7, 9, 11, 13, 15]) (hd : d < 16)
    (h : 0 < x ∧ 0 < y ∧ 0 < z ∧ 2 * x < m ∧ 2 * y < m ∧ 2 * z < m ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      d ∣ m) :
    (Nat.gcd (Nat.gcd m x) y = 1 ∧ Nat.gcd (Nat.gcd m z) d = 1) ∨
    (Nat.gcd (Nat.gcd m x) z = 1 ∧ Nat.gcd (Nat.gcd m y) d = 1) ∨
    (Nat.gcd (Nat.gcd m y) z = 1 ∧ Nat.gcd (Nat.gcd m x) d = 1) ∨
    (m = 15 ∧ 3 ∣ d ∧ ((x = 3 ∧ y = 6) ∨ (x = 6 ∧ y = 3) ∨ (x = 3 ∧ z = 6) ∨ (x = 6 ∧ z = 3) ∨
      (y = 3 ∧ z = 6) ∨ (y = 6 ∧ z = 3))) := by
  have H := tripleTable_ok
  simp only [tripleTable, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq] at H
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have hb : Nat.beq (m % d) 0 = true := by rw [Nat.mod_eq_zero_of_dvd h10]; rfl
  have H := (H m hm d hd).resolve_left (by rw [hb]; simp)
  exact (H x (by lia) y (by lia) z (by lia)).resolve_left fun h' =>
    h' ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- A good choice of two jumps. -/
lemma avoidsTwo_of_good_triple {n q m x y z a : ℕ} (hn : n = q * m) (hq5 : 5 ≤ q) (hm : 7 ≤ m)
    (hJ : GoodJumps n ({q * x, q * y} ∪ {q * z, a})) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (haq : Nat.Coprime a q) (h1 : Nat.gcd (Nat.gcd m x) y = 1)
    (h2 : Nat.gcd (Nat.gcd m z) (Nat.gcd a m) = 1) :
    AvoidsTwo n ({q * x, q * y} ∪ {q * z, a}) := by
  have hq0 : 0 < q := by lia
  have hinj : ∀ u v, u ≠ v → q * u ≠ q * v := fun u v h e => h (Nat.eq_of_mul_eq_mul_left hq0 e)
  have hqa : ∀ u, q * u ≠ a := fun u e => by
    have : q ∣ Nat.gcd a q := Nat.dvd_gcd ⟨u, e.symm⟩ dvd_rfl
    rw [haq, Nat.dvd_one] at this
    lia
  refine avoidsTwo_of_triple hn hq5 hm hJ (hinj _ _ hxy) (hqa z) ?_ ⟨x, rfl⟩ ⟨y, rfl⟩ ⟨z, rfl⟩ ?_ ?_
  · rw [Finset.disjoint_left]
    intro w hw hw'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw hw'
    rcases hw with rfl | rfl <;> rcases hw' with h | h
    exacts [hinj _ _ hxz h, hqa _ h, hinj _ _ hyz h, hqa _ h]
  · rw [hn, Nat.gcd_mul_left, Nat.gcd_mul_left, h1, mul_one]
  · set g := Nat.gcd (Nat.gcd n (q * z)) a with hg
    have g1 : g ∣ a := Nat.gcd_dvd_right _ _
    have g2 : g ∣ n := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    have g3 : g ∣ q * z := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    have g4 : Nat.Coprime g q := haq.coprime_dvd_left g1
    have g5 : g ∣ m := g4.dvd_of_dvd_mul_left (hn ▸ g2)
    have g6 : g ∣ z := g4.dvd_of_dvd_mul_left g3
    have := Nat.dvd_gcd (Nat.dvd_gcd g5 g6) (Nat.dvd_gcd g1 g5)
    rw [h2] at this
    exact Nat.dvd_one.mp this

/-- The jumps `3 q, 6 q, w q` of the subgroup of order 15, and a multiple `a` of 3. -/
lemma avoidsTwo_of_fifteen {n q w a : ℕ} (hn : n = q * 15) (hq7 : 7 ≤ q) (hw0 : 0 < w)
    (hw : 2 * w < 15) (h3 : w ≠ 3) (h6 : w ≠ 6)
    (hJ : GoodJumps n ({q * w, q * 3} ∪ {q * 6, a})) (haq : Nat.Coprime a q) (ha3 : 3 ∣ a) :
    AvoidsTwo n ({q * w, q * 3} ∪ {q * 6, a}) := by
  classical
  have hq0 : 0 < q := by lia
  have hqa : ∀ u, q * u ≠ a := fun u e => by
    have : q ∣ Nat.gcd a q := Nat.dvd_gcd ⟨u, e.symm⟩ dvd_rfl
    rw [haq, Nat.dvd_one] at this
    lia
  have hinj : ∀ u v, u ≠ v → q * u ≠ q * v := fun u v h e => h (Nat.eq_of_mul_eq_mul_left hq0 e)
  have hg : Nat.gcd (Nat.gcd 15 w) 3 = 1 := by
    have : ∀ w < 8, 0 < w → w ≠ 3 → w ≠ 6 → Nat.gcd (Nat.gcd 15 w) 3 = 1 := by decide
    exact this w (by lia) hw0 h3 h6
  obtain ⟨F⟩ := exists_squareColouring (k := 15) rfl (by norm_num) h3 hw0 hw (by norm_num)
    (by norm_num) hg
  have F' := F.toBlock
  rw [← Finset.card_pair h3] at F'
  have himg : ({w, 3} : Finset ℕ).image (q * ·) = {q * w, q * 3} := by
    rw [Finset.image_insert, Finset.image_singleton]
  have hd : Disjoint ({q * w, q * 3} : Finset ℕ) {q * 6, a} := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv hv'
    rcases hv with rfl | rfl <;> rcases hv' with h | h
    exacts [hinj _ _ h6 h, hqa _ h, hinj _ _ (by norm_num) h, hqa _ h]
  have hh : 3 = Nat.gcd (Nat.gcd n (q * 6)) a := by
    have h3q : Nat.Coprime 3 q := haq.coprime_dvd_left ha3
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (Nat.dvd_gcd (hn ▸ Dvd.dvd.mul_left (by norm_num) q)
        (Dvd.dvd.mul_left (by norm_num) q)) ha3
    · set g := Nat.gcd (Nat.gcd n (q * 6)) a
      have g1 : g ∣ a := Nat.gcd_dvd_right _ _
      have g2 : g ∣ n := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
      have g3 : g ∣ q * 6 := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
      have g4 : Nat.Coprime g q := haq.coprime_dvd_left g1
      have := Nat.dvd_gcd (g4.dvd_of_dvd_mul_left (hn ▸ g2)) (g4.dvd_of_dvd_mul_left g3)
      simpa using this
  have := avoidsTwo_of_block_and_index_pair (h := 3) hn (by lia) (by norm_num) Finset.card_le_four F'
    (hqa 6) (by rw [himg]; exact hd) (by rw [himg]; exact hJ) hh (haq.coprime_dvd_left ha3)
    (Or.inr ⟨by lia, Or.inr haq⟩) (by lia)
  rwa [himg] at this

/-- The table for `n = 75`. -/
lemma quad2OK_75 {x y z a : ℕ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) (hz : z < 8)
    (ha5 : a % 5 ≠ 0) (ha : a < 38)
    (hg : Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd 75 (5 * x)) (5 * y)) (5 * z)) a = 1) :
    quad2OK 75 (5 * x) (5 * y) (5 * z) a = true := by
  have H := quads75_ok
  simp only [quads75, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    bne_iff_ne] at H
  rcases H z hz y hyz x hxy with h | h
  · exact absurd h hx.ne'
  · rcases h a ha with h | h | h
    · exact absurd h ha5
    · exact absurd hg h
    · exact h

/-- Rearrangements of four elements. -/
lemma four_perm (a b c d : ℕ) :
    ({a, b, c, d} : Finset ℕ) = {c, a, b, d} ∧ ({a, b, c, d} : Finset ℕ) = {c, b, a, d} ∧
    ({a, b, c, d} : Finset ℕ) = {b, a, c, d} ∧ ({a, b, c, d} : Finset ℕ) = {b, c, a, d} ∧
    ({a, b, c, d} : Finset ℕ) = {a, c, b, d} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> simp only [Finset.mem_insert, Finset.mem_singleton] <;>
    tauto

/-- Splittings of four elements into two pairs. -/
lemma four_split (a b c d : ℕ) :
    ({a, b, c, d} : Finset ℕ) = {a, b} ∪ {c, d} ∧ ({a, b, c, d} : Finset ℕ) = {a, c} ∪ {b, d} ∧
    ({a, b, c, d} : Finset ℕ) = {b, c} ∪ {a, d} := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] <;> tauto

/-- **Three jumps in a subgroup of order 7 to 15.** -/
theorem avoidsTwo_of_small_triple {n q m x y z a : ℕ} (hn : n = q * m) (hq5 : 5 ≤ q)
    (hm : m ∈ [7, 9, 11, 13, 15]) (hJ : GoodJumps n {q * x, q * y, q * z, a}) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) (haq : Nat.Coprime a q) :
    AvoidsTwo n {q * x, q * y, q * z, a} := by
  classical
  have hq0 : 0 < q := by lia
  have hm7 : 7 ≤ m ∧ m ≤ 15 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; lia
  have hlt : ∀ w, q * w ∈ ({q * x, q * y, q * z, a} : Finset ℕ) → 0 < w ∧ 2 * w < m := fun w hw => by
    refine ⟨Nat.pos_of_mul_pos_left (hJ.pos _ hw), ?_⟩
    have := hJ.lt _ hw
    rw [hn, show 2 * (q * w) = q * (2 * w) by ring] at this
    exact Nat.lt_of_mul_lt_mul_left this
  have px := hlt x (by simp)
  have py := hlt y (by simp)
  have pz := hlt z (by simp)
  have hdm : Nat.gcd a m ≤ m := Nat.le_of_dvd (by lia) (Nat.gcd_dvd_right _ _)
  obtain ⟨e1, e2, e3⟩ := four_split (q * x) (q * y) (q * z) a
  rcases triple_choice hm (x := x) (y := y) (z := z) (d := Nat.gcd a m) (by lia)
    ⟨px.1, py.1, pz.1, px.2, py.2, pz.2, hxy, hxz, hyz, Nat.gcd_dvd_right _ _⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
  · rw [e1] at hJ ⊢; exact avoidsTwo_of_good_triple hn hq5 hm7.1 hJ hxy hxz hyz haq h1 h2
  · rw [e2] at hJ ⊢; exact avoidsTwo_of_good_triple hn hq5 hm7.1 hJ hxz hxy hyz.symm haq h1 h2
  · rw [e3] at hJ ⊢
    exact avoidsTwo_of_good_triple hn hq5 hm7.1 hJ hyz hxy.symm hxz.symm haq h1 h2
  · obtain ⟨rfl, h3, h⟩ := h
    have ha3 : 3 ∣ a := h3.trans (Nat.gcd_dvd_left _ _)
    -- the third jump
    obtain ⟨w, hw0, hw, hw3, hw6, hset⟩ : ∃ w, 0 < w ∧ 2 * w < 15 ∧ w ≠ 3 ∧ w ≠ 6 ∧
        ({q * x, q * y, q * z, a} : Finset ℕ) = {q * w, q * 3, q * 6, a} := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨z, pz.1, pz.2, hxz.symm, hyz.symm, (four_perm _ _ _ _).1⟩
      · exact ⟨z, pz.1, pz.2, hyz.symm, hxz.symm, (four_perm _ _ _ _).2.1⟩
      · exact ⟨y, py.1, py.2, hxy.symm, hyz, (four_perm _ _ _ _).2.2.1⟩
      · exact ⟨y, py.1, py.2, hyz, hxy.symm, (four_perm _ _ _ _).2.2.2.1⟩
      · exact ⟨x, px.1, px.2, hxy, hxz, rfl⟩
      · exact ⟨x, px.1, px.2, hxz, hxy, (four_perm _ _ _ _).2.2.2.2⟩
    have e : ({q * w, q * 3, q * 6, a} : Finset ℕ) = {q * w, q * 3} ∪ {q * 6, a} :=
      (four_split _ _ _ _).1
    rw [hset] at hJ ⊢
    have h3q : Nat.Coprime 3 q := haq.coprime_dvd_left ha3
    have hqo : q % 2 = 1 := by
      have := hJ.odd; rw [hn] at this; exact Nat.odd_iff.mp (Nat.odd_mul.mp this).1
    rcases Nat.lt_or_ge q 7 with hq7 | hq7
    · obtain rfl : q = 5 := by lia
      obtain rfl : n = 75 := by rw [hn]
      clear hn
      have pa := hJ.lt a (by simp)
      have pa0 := hJ.pos a (by simp)
      have ha5 : a % 5 ≠ 0 := fun h0 => by
        have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (dvd_refl 5)
        rw [haq] at this
        lia
      have hne5 : ∀ u, 5 * u ≠ a := fun u e => ha5 (by lia)
      have hw37 : w < 3 ∨ (3 < w ∧ w < 6) ∨ (6 < w ∧ w < 8) := by lia
      have hg1 : ∀ g, g ∣ 75 → g ∣ 5 * w → g ∣ 5 * 3 → g ∣ a → g = 1 := by
        intro g g1 g2 g3 g4
        have c5 : Nat.Coprime g 5 := haq.coprime_dvd_left g4
        have d1 := c5.dvd_of_dvd_mul_left g2
        have d2 := c5.dvd_of_dvd_mul_left g3
        rcases (Nat.dvd_prime Nat.prime_three).mp d2 with h | h
        · exact h
        · subst h
          exfalso
          obtain ⟨k, hk⟩ := d1
          lia
      rcases hw37 with h | h | h
      · refine avoidsTwo_of_quad2 hJ (by lia) (by lia) (hne5 _) (by lia) (hne5 _) (hne5 _)
          (quad2OK_75 hw0 h (by norm_num) (by norm_num) ha5 (by lia) (hg1 _ ?_ ?_ ?_ ?_))
        · exact (((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans
            (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_left _ _)
        · exact (((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans
            (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_right _ _)
        · exact ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_right _ _)
        · exact Nat.gcd_dvd_right _ _
      · have es : ({5 * w, 5 * 3, 5 * 6, a} : Finset ℕ) = {5 * 3, 5 * w, 5 * 6, a} :=
          (four_perm _ _ _ _).2.2.1
        rw [es] at hJ ⊢
        refine avoidsTwo_of_quad2 hJ (by lia) (by lia) (hne5 _) (by lia) (hne5 _) (hne5 _)
          (quad2OK_75 (by norm_num) h.1 h.2 (by norm_num) ha5 (by lia) (hg1 _ ?_ ?_ ?_ ?_))
        · exact (((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans
            (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_left _ _)
        · exact ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_right _ _)
        · exact (((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans
            (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_right _ _)
        · exact Nat.gcd_dvd_right _ _
      · have es : ({5 * w, 5 * 3, 5 * 6, a} : Finset ℕ) = {5 * 3, 5 * 6, 5 * w, a} :=
          (four_perm _ _ _ _).2.2.2.1
        rw [es] at hJ ⊢
        refine avoidsTwo_of_quad2 hJ (by lia) (by lia) (hne5 _) (by lia) (hne5 _) (hne5 _)
          (quad2OK_75 (by norm_num) (by norm_num) h.1 h.2 ha5 (by lia) (hg1 _ ?_ ?_ ?_ ?_))
        · exact (((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans
            (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_left _ _)
        · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
        · exact (((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans
            (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_right _ _)
        · exact Nat.gcd_dvd_right _ _
    · rw [e] at hJ ⊢
      exact avoidsTwo_of_fifteen hn hq7 hw0 hw hw3 hw6 hJ haq ha3

end EcdCirculants
