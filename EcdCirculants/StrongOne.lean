import EcdCirculants.LargeOrder

/-!
# The property `AvoidsTwo` for two jumps

`StrongFor 1`: for a connected pair of jumps and odd `n ≠ 5`, any two vertices can be avoided by the
last class of a colouring.  For `n ≥ 9` a last class that is a single 4-cycle can be translated away
from two vertices; for `n = 7` there are nine tables.  With `LargeOrder.lean` this settles four jumps
and large `n`.
-/

namespace EcdCirculants

/-- A last class on fewer than `n / 2` vertices can be translated away from two vertices. -/
lemma avoidsTwo_of_card {n : ℕ} [NeZero n] {J : Finset ℕ} {S : Finset (ZMod n)}
    (F : BlockColouring n J J.card S) (h : 2 * S.card < n) : AvoidsTwo n J := by
  classical
  intro x y
  obtain ⟨s, hs⟩ := exists_free ((S.image fun w => x - w) ∪ S.image fun w => y - w) (by
    refine lt_of_le_of_lt ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le)) ?_
    lia)
  refine ⟨_, fun hx => hs ?_, fun hy => hs ?_, ⟨F.translate s⟩⟩
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w, hw, by simp⟩)
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hy
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, hw, by simp⟩)

/-- It is enough to avoid `0` and one of `d`, `-d`, for every `d`. -/
lemma avoidsTwo_of_diff {n : ℕ} {J : Finset ℕ}
    (h : ∀ d : ZMod n, ∃ d' : ZMod n, (d = d' ∨ d = -d') ∧ ∃ S : Finset (ZMod n), 0 ∉ S ∧ d' ∉ S ∧
      Nonempty (BlockColouring n J J.card S)) : AvoidsTwo n J := by
  intro x y
  obtain ⟨d, hd, S, h1, h2, ⟨F⟩⟩ := h (y - x)
  rcases hd with hd | hd
  · refine ⟨_, fun hx => h1 ?_, fun hy => h2 ?_, ⟨F.translate x⟩⟩
    · obtain ⟨w, hw, e⟩ := Finset.mem_map.mp hx
      have e : w + x = x := e
      rwa [show w = 0 by linear_combination e] at hw
    · obtain ⟨w, hw, e⟩ := Finset.mem_map.mp hy
      have e : w + x = y := e
      rwa [show w = d by linear_combination e + hd] at hw
  · refine ⟨_, fun hx => h2 ?_, fun hy => h1 ?_, ⟨F.translate y⟩⟩
    · obtain ⟨w, hw, e⟩ := Finset.mem_map.mp hx
      have e : w + y = x := e
      rwa [show w = d by linear_combination e - hd] at hw
    · obtain ⟨w, hw, e⟩ := Finset.mem_map.mp hy
      have e : w + y = y := e
      rwa [show w = 0 by linear_combination e] at hw

/-- The forward colouring given by rows of colours, one row for each jump of `J`; the number `2 i + b`
stands for class `i` and bit `b`, and class `c` is the last one. -/
def tableColour (c : ℕ) {m : ℕ} (J : List ℕ) (R : List (List ℕ)) (j : ℕ) (w : ZMod m) :
    Option (Fin c) × Bool :=
  let x := (R.getD (J.idxOf j) []).getD w.val 0
  (if h : x / 2 < c then some ⟨x / 2, h⟩ else none, x % 2 = 1)

/-- The conditions of `BlockColouring` for `tableColour`, with a last class that avoids `0`, `d`. -/
def TableOk (m c : ℕ) (J : List ℕ) (d : ZMod m) (R : List (List ℕ)) : Prop :=
  let f := tableColour c (m := m) J R
  (∀ w, ∀ j ∈ J, ∀ σ, ∃ j' ∈ J, ∃ σ', (j', σ') ≠ (j, σ) ∧ (hc f w j' σ').1 = (hc f w j σ).1) ∧
  (∀ w, ∀ j ∈ J, ∀ j' ∈ J, ∀ σ σ', (j, σ) ≠ (j', σ') →
    (hc f w j σ).1 = (hc f w j' σ').1 → (hc f w j σ).2 ≠ (hc f w j' σ').2) ∧
  (∀ j ∈ J, ∀ σ, (hc f 0 j σ).1 ≠ none ∧ (hc f d j σ).1 ≠ none)

instance (m c : ℕ) [NeZero m] (J : List ℕ) (d : ZMod m) (R : List (List ℕ)) :
    Decidable (TableOk m c J d R) := by
  unfold TableOk; infer_instance

lemma TableOk.exists_colouring {m c : ℕ} [NeZero m] {J : List ℕ} {d : ZMod m} {R : List (List ℕ)}
    (h : TableOk m c J d R) : ∃ S : Finset (ZMod m), 0 ∉ S ∧ d ∉ S ∧
      Nonempty (BlockColouring m J.toFinset c S) := by
  classical
  refine ⟨Finset.univ.filter fun w => ∃ j ∈ J, ∃ σ, (hc (tableColour c J R) w j σ).1 = none,
    fun h0 => ?_, fun h0 => ?_, ⟨⟨tableColour c J R, ?_, ?_, ?_⟩⟩⟩
  · obtain ⟨j, hj, σ, e⟩ := (Finset.mem_filter.mp h0).2
    exact (h.2.2 j hj σ).1 e
  · obtain ⟨j, hj, σ, e⟩ := (Finset.mem_filter.mp h0).2
    exact (h.2.2 j hj σ).2 e
  · intro w j hj σ
    obtain ⟨j', hj', h'⟩ := h.1 w j (List.mem_toFinset.mp hj) σ
    exact ⟨j', List.mem_toFinset.mpr hj', h'⟩
  · exact fun w j hj j' hj' =>
      h.2.1 w j (List.mem_toFinset.mp hj) j' (List.mem_toFinset.mp hj')
  · exact fun w j hj σ e =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, List.mem_toFinset.mp hj, σ, e⟩

/-- Three tables for a pair of jumps and `n = 7`. -/
lemma avoidsTwo_seven {J : List ℕ} (hJ : J.toFinset.card = 2) (R₁ R₂ R₃ : List (List ℕ))
    (h₁ : TableOk 7 2 J 1 R₁) (h₂ : TableOk 7 2 J 2 R₂) (h₃ : TableOk 7 2 J 3 R₃) :
    AvoidsTwo 7 J.toFinset := by
  refine avoidsTwo_of_diff fun d => ?_
  rw [hJ]
  have hd : ∀ d : ZMod 7, d = 0 ∨ (d = 1 ∨ d = -1) ∨ (d = 2 ∨ d = -2) ∨ (d = 3 ∨ d = -3) := by
    decide
  rcases hd d with rfl | hd | hd | hd
  · obtain ⟨S, h1, -, h3⟩ := h₁.exists_colouring
    exact ⟨0, Or.inl rfl, S, h1, h1, h3⟩
  · exact ⟨1, hd, h₁.exists_colouring⟩
  · exact ⟨2, hd, h₂.exists_colouring⟩
  · exact ⟨3, hd, h₃.exists_colouring⟩

/-- The nine tables for `n = 7`. -/
lemma avoidsTwo_seven_tables :
    AvoidsTwo 7 {1, 2} ∧ AvoidsTwo 7 {1, 3} ∧ AvoidsTwo 7 {2, 3} := by
  refine ⟨?_, ?_, ?_⟩
  · exact avoidsTwo_seven (J := [1, 2]) rfl [[3, 1, 3, 5, 1, 5, 1], [2, 2, 0, 4, 4, 0, 0]]
        [[3, 1, 3, 5, 1, 5, 1], [2, 2, 0, 4, 4, 0, 0]]
        [[0, 5, 3, 0, 1, 0, 1], [2, 1, 4, 2, 5, 3, 4]] (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
  · exact avoidsTwo_seven (J := [1, 3]) rfl [[1, 0, 1, 4, 5, 4, 3], [0, 3, 3, 5, 2, 2, 2]]
        [[3, 2, 3, 5, 4, 5, 0], [2, 0, 0, 4, 1, 1, 1]]
        [[0, 5, 0, 2, 5, 0, 2], [1, 4, 4, 3, 3, 1, 1]] (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
  · exact avoidsTwo_seven (J := [2, 3]) rfl [[2, 2, 3, 5, 2, 0, 3], [3, 0, 4, 4, 1, 1, 5]]
        [[0, 5, 2, 0, 5, 2, 2], [1, 4, 1, 4, 3, 3, 3]]
        [[0, 3, 1, 0, 0, 1, 4], [2, 2, 4, 1, 3, 5, 5]] (by decide +kernel) (by decide +kernel)
        (by decide +kernel)

/-- **Two jumps.** For odd `n ≠ 5` and a connected pair of jumps, the last class of a colouring can
avoid any two vertices.

**2つのジャンプ。** 奇数 `n ≠ 5` と、連結な2つのジャンプについて、どの2頂点も、彩色の最後の類が
通らないようにできる。 -/
theorem strongFor_one : StrongFor 1 := by
  classical
  intro n J hJ hc hcon h5
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
  have ha := hJ.pos a (by simp)
  have hb := hJ.pos b (by simp)
  have ha2 := hJ.lt a (by simp)
  have hb2 := hJ.lt b (by simp)
  have hno : n % 2 = 1 := Nat.odd_iff.mp hJ.odd
  have : NeZero n := ⟨by lia⟩
  rcases Nat.lt_or_ge n 9 with h9 | h9
  · obtain rfl : n = 7 := by lia
    have ha3 : a ≤ 3 := by lia
    have hb3 : b ≤ 3 := by lia
    have H : ({a, b} : Finset ℕ) = {1, 2} ∨ ({a, b} : Finset ℕ) = {1, 3} ∨
        ({a, b} : Finset ℕ) = {2, 3} := by
      interval_cases a <;> interval_cases b <;> first | exact absurd rfl hab | decide
    rcases H with H | H | H <;> rw [H]
    exacts [avoidsTwo_seven_tables.1, avoidsTwo_seven_tables.2.1, avoidsTwo_seven_tables.2.2]
  · have hg : Nat.gcd (Nat.gcd n a) b = 1 := by
      refine Nat.dvd_one.mp ?_
      rw [← hcon]
      refine Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
        (Finset.dvd_gcd fun x hx => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
      · exact Nat.gcd_dvd_right _ _
    obtain ⟨F⟩ := exists_squareColouring hno (by lia) hab ha ha2 hb hb2 hg
    obtain ⟨S, hS, ⟨F'⟩⟩ : ∃ S : Finset (ZMod n), S.card ≤ 4 ∧
        Nonempty (BlockColouring n {a, b} ({a, b} : Finset ℕ).card S) :=
      ⟨_, Finset.card_le_four, by rw [Finset.card_pair hab]; exact ⟨F.toBlock⟩⟩
    exact avoidsTwo_of_card F' (by lia)

/-- Four jumps and large `n`, with the stronger property. (The ecd index for all `n` is Theorem 10.) -/
theorem avoidsTwo_four_jumps_large {n : ℕ} {J : Finset ℕ} (hJ : GoodJumps n J) (hc : J.card = 4)
    (hcon : Nat.gcd n (J.gcd id) = 1) (hN : orderBound 2 ≤ n) : AvoidsTwo n J :=
  avoidsTwo_of_orderBound_le (by norm_num) (fun s h0 h2 => by
    obtain rfl : s = 1 := by lia
    exact strongFor_one) hJ hc hcon hN

end EcdCirculants
