import EcdCirculants.TwelveRules
import EcdCirculants.LargeTwelve

/-!
# All orders of six jumps for a given `n`

`typesOK` goes through all nondecreasing lists of six divisors of `n` and checks that one of the
following rules applies: three pairs of order greater than 32 (`pm6L`), four jumps in a small
subgroup (`ruleQ`), a class in the list `G` (`ruleP`), an entry of the list `H`.  Together with the
checks of the classes this gives the ecd index of all connected `C_n(J)` with six jumps
(`ecdIndexEq_of_orderCheck`).  The lists are in `Instances/Pack*.lean`.
-/

namespace EcdCirculants

/-- The 15 ways to split six positions into three pairs. -/
def arrL : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5], [0, 1, 2, 4, 3, 5], [0, 1, 2, 5, 3, 4], [0, 2, 1, 3, 4, 5],
   [0, 2, 1, 4, 3, 5], [0, 2, 1, 5, 3, 4], [0, 3, 1, 2, 4, 5], [0, 3, 1, 4, 2, 5],
   [0, 3, 1, 5, 2, 4], [0, 4, 1, 2, 3, 5], [0, 4, 1, 3, 2, 5], [0, 4, 1, 5, 2, 3],
   [0, 5, 1, 2, 3, 4], [0, 5, 1, 3, 2, 4], [0, 5, 1, 4, 2, 3]]

/-- Two positions, then the other four. -/
def arrQ : List (List ℕ) :=
  [[4, 5, 0, 1, 2, 3], [3, 5, 0, 1, 2, 4], [3, 4, 0, 1, 2, 5], [2, 5, 0, 1, 3, 4],
   [2, 4, 0, 1, 3, 5], [2, 3, 0, 1, 4, 5], [1, 5, 0, 2, 3, 4], [1, 4, 0, 2, 3, 5],
   [1, 3, 0, 2, 4, 5], [1, 2, 0, 3, 4, 5], [0, 5, 1, 2, 3, 4], [0, 4, 1, 2, 3, 5],
   [0, 3, 1, 2, 4, 5], [0, 2, 1, 3, 4, 5], [0, 1, 2, 3, 4, 5]]

/-- The type of the lists `H`: the orders, an arrangement of them, and arrangements of the jumps. -/
abbrev Entry3 := List ℕ × List ℕ × List (List ℕ)

/-- Three pairs of order greater than 32. -/
def ruleL : List ℕ → Bool
  | [a, b, c, d, e, f] => Nat.blt 32 (Nat.lcm a b) && Nat.blt 32 (Nat.lcm c d) &&
      Nat.blt 32 (Nat.lcm e f)
  | _ => false

/-- The last four generate a subgroup of order `m ≤ 31`, the first two one of index `h`, and
`quad_core` applies. -/
def ruleQ (n : ℕ) : List ℕ → Bool
  | [a, b, c, d, e, f] =>
    Nat.ble (Nat.lcm (Nat.lcm (Nat.lcm c d) e) f) 31 &&
      (Nat.ble 17 (Nat.lcm (Nat.lcm (Nat.lcm c d) e) f) && Nat.blt 16 (Nat.lcm a b) ||
        Nat.blt 1 (n / Nat.lcm (Nat.lcm (Nat.lcm c d) e) f) &&
          Nat.blt (3 * (n / Nat.lcm a b - 1)) (n / Nat.lcm (Nat.lcm (Nat.lcm c d) e) f))
  | _ => false

/-- The orders belong to a class of `G`. -/
def ruleP (G : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : List ℕ → Bool
  | [a, b, c, d, e, f] => G.contains (a, b, c, d, Nat.lcm e f)
  | _ => false

/-- The pair generates a subgroup of order greater than 32. -/
def lg32 (a b : ℕ) : Bool := Nat.blt 32 (Nat.div (Nat.mul a b) (Nat.gcd a b))

lemma lg32_eq (a b : ℕ) : lg32 a b = Nat.blt 32 (Nat.lcm a b) := rfl

/-- One of the six pairs from `a, b, c, d` generates a subgroup of order greater than 32. -/
def some6 (a b c d : ℕ) : Bool :=
  lg32 a b || lg32 a c || lg32 a d || lg32 b c || lg32 b d || lg32 c d

/-- `ruleL` for one of the 15 arrangements, in a form that is quick to evaluate. -/
def pm6L (a b c d e f : ℕ) : Bool :=
  lg32 a f && (lg32 b e && lg32 c d || lg32 b d && lg32 c e || lg32 b c && lg32 d e) ||
  lg32 a e && (lg32 b f && lg32 c d || lg32 b d && lg32 c f || lg32 b c && lg32 d f) ||
  lg32 a d && (lg32 b f && lg32 c e || lg32 b e && lg32 c f || lg32 b c && lg32 e f) ||
  lg32 a c && (lg32 b f && lg32 d e || lg32 b e && lg32 d f || lg32 b d && lg32 e f) ||
  lg32 a b && (lg32 c f && lg32 d e || lg32 c e && lg32 d f || lg32 c d && lg32 e f)

/-- A number that identifies the orders `t < 1000`. -/
def key (t : List ℕ) : ℕ := t.foldl (fun x o => Nat.add (Nat.mul 1000 x) o) 0

/-- `ruleQ`, `ruleP` or an entry of `H` applies to the orders `t`, or there are no such jumps.
The list `W` gives the arrangement for `ruleP`; its entries are found by `key`. -/
def typeOK (n : ℕ) (G : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (W : List (ℕ × List ℕ)) (H : List Entry3)
    (t : List ℕ) : Bool :=
  !Nat.beq (t.foldl Nat.lcm 1) n ||
    (ev (key t) fun x => W.any fun w =>
      Nat.beq w.1 x && (w.2.isPerm [0, 1, 2, 3, 4, 5] && ruleP G (arr w.2 t))) ||
    (H.any fun x => x.1 == t) ||
    (t.any fun o => Nat.blt o 32 && Nat.blt (jl n o).length (t.count o)) ||
    arrQ.any fun p => ruleQ n (arr p t)

/-- The divisors of `n` from 3 on. -/
def divs (n : ℕ) : List ℕ := (List.range (n + 1)).filter fun d => Nat.ble 3 d && n % d == 0

/-- `pm6L` or `typeOK` for all nondecreasing lists of six elements of `D`. If the fourth element is
greater than 32, or if the fifth one is and `some6` holds, there are three pairs of order greater
than 32. -/
def typesOK (n : ℕ) (G : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (W : List (ℕ × List ℕ)) (H : List Entry3)
    (D : List ℕ) : Bool :=
  D.all fun a => D.all fun b => Nat.blt b a || D.all fun c => Nat.blt c b ||
    D.all fun d => Nat.blt d c || Nat.blt 32 d || D.all fun e => Nat.blt e d ||
      (Nat.blt 32 e && some6 a b c d) || D.all fun f => Nat.blt f e || pm6L a b c d e f ||
        typeOK n G W H [a, b, c, d, e, f]

/-- All checks for the order `n`; `D` is the list of its divisors from 3 on. -/
def orderCheck (n : ℕ) (D : List ℕ) (G : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (W : List (ℕ × List ℕ))
    (H : List Entry3) : Bool :=
  divs n == D && (G.all fun K => classOK n K) &&
    (H.all fun y => y.2.1.isPerm [0, 1, 2, 3, 4, 5] && class3OK n (arr y.2.1 y.1) y.2.2) &&
      typesOK n G W H D

/-! ### Correctness -/

lemma arrL_perm : ∀ p ∈ arrL, p.isPerm [0, 1, 2, 3, 4, 5] = true := by decide +kernel
lemma arrQ_perm : ∀ p ∈ arrQ, p.isPerm [0, 1, 2, 3, 4, 5] = true := by decide +kernel

/-- Rearranged jumps and their orders. -/
lemma arr_spec {n : ℕ} {L p : List ℕ} (h : Six n L) (hL : L.length = 6)
    (hp : p.isPerm [0, 1, 2, 3, 4, 5] = true) : ∃ a b c d e f, Six n [a, b, c, d, e, f] ∧
      L.toFinset = [a, b, c, d, e, f].toFinset ∧
        arr p (L.map (ord n)) = [a, b, c, d, e, f].map (ord n) := by
  have h1 := arr_perm hp hL
  have h2 := h.perm h1
  have h3 := (toFinset_perm h1).symm
  rw [arr_map _ hp hL]
  have h4 : (arr p L).length = 6 := h1.length_eq.trans hL
  generalize arr p L = L' at *
  match L', h4 with
  | [a, b, c, d, e, f], _ => exact ⟨a, b, c, d, e, f, h2, h3, rfl⟩

lemma ruleL_of_pm6L {a b c d e f : ℕ} (h : pm6L a b c d e f = true) :
    ∃ p ∈ arrL, ruleL (arr p [a, b, c, d, e, f]) = true := by
  rw [← List.any_eq_true]
  have key : ∀ x y z u v w : ℕ, ruleL [x, y, z, u, v, w] = (lg32 x y && lg32 z u && lg32 v w) :=
    fun _ _ _ _ _ _ => by simp only [ruleL, lg32_eq]
  simp only [arrL, List.any_cons, List.any_nil, arr, List.map_cons, List.map_nil,
    List.getD_cons_zero, List.getD_cons_succ, key]
  simp only [pm6L, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (((h | h) | h) | h) | h <;> obtain ⟨h1, (h | h) | h⟩ := h <;>
    obtain ⟨h2, h3⟩ := h <;> simp [h1, h2, h3]

lemma lg32_of_lt {x y : ℕ} (hx : 0 < x) (hy : 32 < y) : 32 < Nat.lcm x y :=
  hy.trans_le (Nat.le_of_dvd (Nat.lcm_pos hx (by lia)) (Nat.dvd_lcm_right x y))

lemma pm6L_of_some6 {a b c d e f : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : 32 < e) (hf : 32 < f) (h : some6 a b c d = true) : pm6L a b c d e f = true := by
  have key : ∀ {x y : ℕ}, 0 < x → 32 < y → lg32 x y = true := fun hx hy =>
    (lg32_eq _ _).trans (Nat.blt_eq.mpr (lg32_of_lt hx hy))
  have e1 := key ha he
  have e2 := key hb he
  have e3 := key hc he
  have e4 := key hd he
  have f1 := key ha hf
  have f2 := key hb hf
  have f3 := key hc hf
  have f4 := key hd hf
  simp only [some6, Bool.or_eq_true] at h
  simp only [pm6L, e1, e2, e3, e4, f1, f2, f3, f4]
  rcases h with ((((h | h) | h) | h) | h) | h <;> simp [h]

lemma count_ord_le {n o : ℕ} {L : List ℕ} (h : Six n L) :
    (L.map (ord n)).count o ≤ (jl n o).length := by
  have hn : 0 < n := by have := h.odd; lia
  rw [List.count, List.countP_map, List.countP_eq_length_filter]
  refine (List.Nodup.subperm (h.nodup.filter _) fun j hj => ?_).length_le
  obtain ⟨hj, ho⟩ := List.mem_filter.mp hj
  exact mem_jl hn (h.bounds j hj).2 (by simpa using ho)

lemma ecdIndexEq_of_ruleL {n : ℕ} {L p : List ℕ} (h : Six n L) (hL : L.length = 6) (hp : p ∈ arrL)
    (ht : ruleL (arr p (L.map (ord n))) = true) : EcdIndexEq (C n L.toFinset) 7 := by
  obtain ⟨a, b, c, d, e, f, h', hs, ho⟩ := arr_spec h hL (arrL_perm p hp)
  rw [ho] at ht
  simp only [List.map_cons, List.map_nil, ruleL, Bool.and_eq_true, Nat.blt_eq] at ht
  rw [hs]
  exact pm_case h'.good h'.nodup rfl ht.1.1 ht.1.2 ht.2

theorem ecdIndexEq_of_typeOK {n : ℕ} {G : List (ℕ × ℕ × ℕ × ℕ × ℕ)} {W : List (ℕ × List ℕ)}
    {H : List Entry3} {L : List ℕ}
    (h : Six n L) (hL : L.length = 6)
    (hcon : ∀ t, t ∣ n → (∀ j ∈ L.toFinset, t ∣ j) → t = 1)
    (hlcm : (L.map (ord n)).foldl Nat.lcm 1 = n) (hG : ∀ K ∈ G, classOK n K = true)
    (hH : ∀ y ∈ H, y.2.1.isPerm [0, 1, 2, 3, 4, 5] = true ∧
      class3OK n (arr y.2.1 y.1) y.2.2 = true)
    (ht : typeOK n G W H (L.map (ord n)) = true) : EcdIndexEq (C n L.toFinset) 7 := by
  have hn : 0 < n := by have := h.odd; lia
  simp only [typeOK, ev_eq, Bool.or_eq_true, List.any_eq_true, beq_iff_eq, Nat.blt_eq,
    Bool.and_eq_true, Bool.not_eq_true'] at ht
  rcases ht with (((ht | ⟨⟨_, p⟩, -, -, hp, ht⟩) | ⟨y, hy, ht⟩) | ⟨o, -, -, ht⟩) | ⟨p, hp, ht⟩
  · rw [hlcm] at ht
    exact absurd ht (by simp)
  · obtain ⟨a, b, c, d, e, f, h', hs, ho⟩ := arr_spec h hL hp
    rw [ho] at ht
    simp only [List.map_cons, List.map_nil, ruleP, List.contains_iff_mem] at ht
    rw [hs]
    exact ecdIndexEq_of_class h' (hG _ ht)
  · obtain ⟨hp, hc⟩ := hH y hy
    obtain ⟨a, b, c, d, e, f, h', hs, ho⟩ := arr_spec h hL hp
    rw [ht, ho] at hc
    rw [hs]
    exact ecdIndexEq_of_class3 h' hc
  · exact absurd ht (count_ord_le h).not_gt
  · obtain ⟨a, b, c, d, e, f, h', hs, ho⟩ := arr_spec h hL (arrQ_perm p hp)
    rw [ho] at ht
    simp only [List.map_cons, List.map_nil, ruleQ, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq,
      Nat.ble_eq] at ht
    obtain ⟨hM, ht⟩ := ht
    rw [hs] at hcon ⊢
    refine quad_core h'.good hcon h'.nodup rfl hM fun q m x hq hm hx _ _ _ => ?_
    have e1 : n / x = Nat.lcm (ord n a) (ord n b) := by rw [hx]; exact pair_order hn
    have e2 : n / (n / x) = x :=
      Nat.div_div_self (hx ▸ (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)) hn.ne'
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hq; lia
    have e3 : n / m = q := by rw [hq]; exact Nat.mul_div_cancel _ hm0
    have hm' : m = Nat.lcm (Nat.lcm (Nat.lcm (ord n c) (ord n d)) (ord n e)) (ord n f) := hm
    rw [← hm', e3, ← e1, e2] at ht
    exact ht.imp id fun h => ⟨h.1, Or.inl h.2⟩

lemma ord_mem_divs {n j : ℕ} (hno : n % 2 = 1) (h0 : 0 < j) (h2 : 2 * j < n) :
    ord n j ∈ divs n := by
  have hn : 0 < n := by lia
  have hd : ord n j ∣ n := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have h1 := Nat.div_mul_cancel (Nat.gcd_dvd_left n j)
  change ord n j * Nat.gcd n j = n at h1
  have hg := Nat.le_of_dvd h0 (Nat.gcd_dvd_right n j)
  simp only [divs, List.mem_filter, List.mem_range, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq]
  refine ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn hd), ?_, Nat.mod_eq_zero_of_dvd hd⟩
  by_contra h3
  generalize ord n j = o at *
  interval_cases o <;> lia

/-- **From the checks to all graphs of order `n`.** If `orderCheck n D G W H` succeeds, every
connected `C_n(J)` with six jumps, `n` odd, has ecd index 7.

**検査から、位数 `n` のすべてのグラフへ。** `orderCheck n D G W H` が成功すれば、`n` が奇数のとき、6つの
ジャンプを持つ連結な `C_n(J)` の ecd 指数は、すべて 7 である。 -/
theorem ecdIndexEq_of_orderCheck {n : ℕ} {D : List ℕ} {G : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
    {W : List (ℕ × List ℕ)} {H : List Entry3} (hx : orderCheck n D G W H = true)
    {J : Finset ℕ} (hJ : GoodJumps n J) (hcard : J.card = 6)
    (hconn : (C n J).Connected) : EcdIndexEq (C n J) 7 := by
  classical
  have hno : n % 2 = 1 := Nat.odd_iff.mp hJ.odd
  have hn : 0 < n := by lia
  simp only [orderCheck, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hx
  obtain ⟨⟨⟨rfl, hG⟩, hH⟩, hT⟩ := hx
  let e₀ := J.orderEmbOfFin hcard
  let τ := Tuple.sort fun i => ord n (e₀ i)
  have hs : Monotone fun i => ord n (e₀ (τ i)) := Tuple.monotone_sort fun i => ord n (e₀ i)
  let e : Fin 6 → ℕ := fun i => e₀ (τ i)
  have hinj : Function.Injective e := e₀.injective.comp τ.injective
  have hmem : ∀ i, e i ∈ J := fun i => J.orderEmbOfFin_mem hcard _
  have hJL : J = [e 0, e 1, e 2, e 3, e 4, e 5].toFinset := by
    have h1 : [e 0, e 1, e 2, e 3, e 4, e 5] = List.ofFn e := by simp [List.ofFn_succ]
    refine (Finset.eq_of_subset_of_card_le (fun j hj => ?_) ?_).symm
    · rw [h1, List.mem_toFinset, List.mem_ofFn] at hj
      obtain ⟨i, rfl⟩ := hj
      exact hmem i
    · rw [hcard, h1, List.toFinset_card_of_nodup (List.nodup_ofFn.mpr hinj), List.length_ofFn]
  have hb : ∀ i, 0 < e i ∧ 2 * e i < n := fun i => ⟨hJ.pos _ (hmem i), hJ.lt _ (hmem i)⟩
  have hD : ∀ i, ord n (e i) ∈ divs n := fun i => ord_mem_divs hno (hb i).1 (hb i).2
  have h6 : Six n [e 0, e 1, e 2, e 3, e 4, e 5] := by
    refine ⟨hno, ?_, fun j hj => ?_⟩
    · have h1 : [e 0, e 1, e 2, e 3, e 4, e 5] = List.ofFn e := by simp [List.ofFn_succ]
      rw [h1]; exact List.nodup_ofFn.mpr hinj
    · have : j ∈ J := by rw [hJL]; exact List.mem_toFinset.mpr hj
      exact ⟨hJ.pos _ this, hJ.lt _ this⟩
  have hcon : ∀ t, t ∣ n → (∀ j ∈ J, t ∣ j) → t = 1 := fun t ht h =>
    eq_one_of_connected hJ hconn ht h
  have hlt : ∀ i j : Fin 6, i ≤ j → ¬ ord n (e j) < ord n (e i) := fun i j hij => (hs hij).not_gt
  have hp : ∀ i, 0 < ord n (e i) := fun i => ord_pos hn
  by_cases h32 : 32 < ord n (e 3)
  · have h4 : 32 < ord n (e 4) := h32.trans_le (hs (show (3 : Fin 6) ≤ 4 by decide))
    have h5 : 32 < ord n (e 5) := h32.trans_le (hs (show (3 : Fin 6) ≤ 5 by decide))
    have hperm : [e 0, e 5, e 1, e 4, e 2, e 3].Perm [e 0, e 1, e 2, e 3, e 4, e 5] := by
      have := (List.isPerm_iff.mp
        (show ([0, 5, 1, 4, 2, 3] : List (Fin 6)).isPerm [0, 1, 2, 3, 4, 5] = true by
          decide)).map fun i : Fin 6 => e i
      exact this
    exact pm_case hJ (hperm.nodup_iff.mpr h6.nodup) (hJL.trans (toFinset_perm hperm).symm)
      (lg32_of_lt (hp 0) h5) (lg32_of_lt (hp 1) h4) (lg32_of_lt (hp 2) h32)
  have ht : pm6L (ord n (e 0)) (ord n (e 1)) (ord n (e 2)) (ord n (e 3)) (ord n (e 4))
      (ord n (e 5)) = true ∨
        typeOK n G W H ([e 0, e 1, e 2, e 3, e 4, e 5].map (ord n)) = true := by
    simp only [typesOK, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] at hT
    have s1 := (hT _ (hD 0) _ (hD 1)).resolve_left (hlt 0 1 (by decide))
    have s2 := (s1 _ (hD 2)).resolve_left (hlt 1 2 (by decide))
    have s3 := (s2 _ (hD 3)).resolve_left (by
      rintro (h | h); exacts [hlt 2 3 (by decide) h, h32 h])
    rcases s3 _ (hD 4) with (h | h) | s4
    · exact absurd h (hlt 3 4 (by decide))
    · have h5 : 32 < ord n (e 5) := h.1.trans_le (hs (show (4 : Fin 6) ≤ 5 by decide))
      exact Or.inl (pm6L_of_some6 (hp 0) (hp 1) (hp 2) (hp 3) h.1 h5 h.2)
    rcases s4 _ (hD 5) with (h | h) | h
    · exact absurd h (hlt 4 5 (by decide))
    · exact Or.inl h
    · exact Or.inr h
  have hlcm : ([e 0, e 1, e 2, e 3, e 4, e 5].map (ord n)).foldl Nat.lcm 1 = n := by
    have hd : ∀ i, ord n (e i) ∣ n := fun i => Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, Nat.lcm_one_left]
    refine Nat.dvd_antisymm (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd
      (hd 0) (hd 1)) (hd 2)) (hd 3)) (hd 4)) (hd 5)) ?_
    refine dvd_of_orders_dvd hn hcon fun j hj => ?_
    rw [hJL, List.mem_toFinset] at hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    have hi : ∃ i, e i = j := by
      rcases hj with h | h | h | h | h | h
      exacts [⟨0, h.symm⟩, ⟨1, h.symm⟩, ⟨2, h.symm⟩, ⟨3, h.symm⟩, ⟨4, h.symm⟩, ⟨5, h.symm⟩]
    obtain ⟨i, rfl⟩ := hi
    exact dvd_lcm6 (fun i => ord n (e i)) i
  rw [hJL] at hcon ⊢
  rcases ht with ht | ht
  · obtain ⟨p, hp, ht⟩ := ruleL_of_pm6L ht
    exact ecdIndexEq_of_ruleL h6 rfl hp ht
  exact ecdIndexEq_of_typeOK h6 rfl hcon hlcm hG
    (fun y hy => by simpa only [Bool.and_eq_true] using hH y hy) ht

end EcdCirculants
