import EcdCirculants.StrongThreeRules

/-!
# All orders of six jumps for a given `n`, with the property `AvoidsTwo`

`strongCheck` goes through all nondecreasing lists of six divisors of `n`, as `orderCheck` in
`TwelveCover.lean`, with the rules for the property `AvoidsTwo`: three pairs of order greater than 32
(`pm6L`), four jumps in a small subgroup (`ruleQS`), a class of the list `G` (`ruleP`), an entry of the
list `H` (`classF`).  If it succeeds, all connected `C_n(J)` with six jumps have the property
(`avoidsTwo_of_strongCheck`).  The lists are in `Instances/Strong*.lean`.
-/

namespace EcdCirculants

/-- `ruleQ`, where the last class has fewer than `n / 2` vertices. -/
def ruleQS (n : ℕ) : List ℕ → Bool
  | [a, b, c, d, e, f] => ruleQ n [a, b, c, d, e, f] &&
      Nat.blt (8 * (n / Nat.lcm (Nat.lcm (Nat.lcm c d) e) f + n / Nat.lcm a b)) n
  | _ => false

/-- One of the rules `ruleP`, `H`, `ruleQS` applies to the orders `t`, or there are no such jumps. -/
def typeS (n : ℕ) (G : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (W : List (ℕ × List ℕ)) (H : List Entry3)
    (t : List ℕ) : Bool :=
  !Nat.beq (t.foldl Nat.lcm 1) n ||
    (ev (key t) fun x => W.any fun w =>
      Nat.beq w.1 x && (w.2.isPerm [0, 1, 2, 3, 4, 5] && ruleP G (arr w.2 t))) ||
    (H.any fun x => x.1 == t) ||
    (t.any fun o => Nat.blt o 32 && Nat.blt (jl n o).length (t.count o)) ||
    arrQ.any fun p => ruleQS n (arr p t)

/-- `pm6L` or `ok` for all nondecreasing lists of six elements of `D`; compare `typesOK`. -/
def typesAll (ok : List ℕ → Bool) (D : List ℕ) : Bool :=
  D.all fun a => D.all fun b => Nat.blt b a || D.all fun c => Nat.blt c b ||
    D.all fun d => Nat.blt d c || Nat.blt 32 d || D.all fun e => Nat.blt e d ||
      (Nat.blt 32 e && some6 a b c d) || D.all fun f => Nat.blt f e || pm6L a b c d e f ||
        ok [a, b, c, d, e, f]

/-- All checks for the order `n`; `D` is the list of its divisors from 3 on. -/
def strongCheck (n : ℕ) (D : List ℕ) (G : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (W : List (ℕ × List ℕ))
    (H : List Entry3) : Bool :=
  divs n == D && (G.all fun K => smallK n K && classOK n K) &&
    (H.all fun y => y.2.1.isPerm [0, 1, 2, 3, 4, 5] && classF n (arr y.2.1 y.1) y.2.2) &&
      typesAll (typeS n G W H) D

/-! ### Correctness -/

/-- The jumps as a list with nondecreasing orders. -/
lemma exists_sorted_six {n : ℕ} {J : Finset ℕ} (hJ : GoodJumps n J) (hcard : J.card = 6)
    (hcon : ∀ t, t ∣ n → (∀ j ∈ J, t ∣ j) → t = 1) :
    ∃ e : Fin 6 → ℕ, J = [e 0, e 1, e 2, e 3, e 4, e 5].toFinset ∧
      Six n [e 0, e 1, e 2, e 3, e 4, e 5] ∧ (Monotone fun i => ord n (e i)) ∧
        ([e 0, e 1, e 2, e 3, e 4, e 5].map (ord n)).foldl Nat.lcm 1 = n := by
  classical
  have hno : n % 2 = 1 := Nat.odd_iff.mp hJ.odd
  have hn : 0 < n := by lia
  let e₀ := J.orderEmbOfFin hcard
  let τ := Tuple.sort fun i => ord n (e₀ i)
  have hs : Monotone fun i => ord n (e₀ (τ i)) := Tuple.monotone_sort fun i => ord n (e₀ i)
  let e : Fin 6 → ℕ := fun i => e₀ (τ i)
  have hinj : Function.Injective e := e₀.injective.comp τ.injective
  have hmem : ∀ i, e i ∈ J := fun i => J.orderEmbOfFin_mem hcard _
  have h1 : [e 0, e 1, e 2, e 3, e 4, e 5] = List.ofFn e := by simp [List.ofFn_succ]
  have hJL : J = [e 0, e 1, e 2, e 3, e 4, e 5].toFinset := by
    refine (Finset.eq_of_subset_of_card_le (fun j hj => ?_) ?_).symm
    · rw [h1, List.mem_toFinset, List.mem_ofFn] at hj
      obtain ⟨i, rfl⟩ := hj
      exact hmem i
    · rw [hcard, h1, List.toFinset_card_of_nodup (List.nodup_ofFn.mpr hinj), List.length_ofFn]
  refine ⟨e, hJL, ⟨hno, by rw [h1]; exact List.nodup_ofFn.mpr hinj, fun j hj => ?_⟩, hs, ?_⟩
  · have : j ∈ J := by rw [hJL]; exact List.mem_toFinset.mpr hj
    exact ⟨hJ.pos _ this, hJ.lt _ this⟩
  · have hd : ∀ i, ord n (e i) ∣ n := fun i => Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, Nat.lcm_one_left]
    refine Nat.dvd_antisymm (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd
      (hd 0) (hd 1)) (hd 2)) (hd 3)) (hd 4)) (hd 5)) ?_
    refine dvd_of_orders_dvd hn hcon fun j hj => ?_
    rw [hJL, h1, List.mem_toFinset, List.mem_ofFn] at hj
    obtain ⟨i, rfl⟩ := hj
    exact dvd_lcm6 (fun i => ord n (e i)) i

/-- `typesAll` covers all sorted lists of orders. -/
lemma of_typesAll {n : ℕ} {ok : List ℕ → Bool} (hT : typesAll ok (divs n) = true) {o : Fin 6 → ℕ}
    (hs : Monotone o) (hD : ∀ i, o i ∈ divs n) (hp : ∀ i, 0 < o i) :
    (∃ p ∈ arrL, ruleL (arr p [o 0, o 1, o 2, o 3, o 4, o 5]) = true) ∨
      ok [o 0, o 1, o 2, o 3, o 4, o 5] = true := by
  have hlt : ∀ i j : Fin 6, i ≤ j → ¬ o j < o i := fun i j hij => (hs hij).not_gt
  by_cases h32 : 32 < o 3
  · left
    have h4 : 32 < o 4 := h32.trans_le (hs (by decide))
    have h5 : 32 < o 5 := h32.trans_le (hs (by decide))
    refine ⟨[0, 5, 1, 4, 2, 3], by decide, ?_⟩
    simp only [arr, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, ruleL,
      Bool.and_eq_true, Nat.blt_eq]
    exact ⟨⟨lg32_of_lt (hp 0) h5, lg32_of_lt (hp 1) h4⟩, lg32_of_lt (hp 2) h32⟩
  simp only [typesAll, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] at hT
  have s1 := (hT _ (hD 0) _ (hD 1)).resolve_left (hlt 0 1 (by decide))
  have s2 := (s1 _ (hD 2)).resolve_left (hlt 1 2 (by decide))
  have s3 := (s2 _ (hD 3)).resolve_left (by
    rintro (h | h); exacts [hlt 2 3 (by decide) h, h32 h])
  rcases s3 _ (hD 4) with (h | h) | s4
  · exact absurd h (hlt 3 4 (by decide))
  · have h5 : 32 < o 5 := h.1.trans_le (hs (by decide))
    exact Or.inl (ruleL_of_pm6L (pm6L_of_some6 (hp 0) (hp 1) (hp 2) (hp 3) h.1 h5 h.2))
  rcases s4 _ (hD 5) with (h | h) | h
  · exact absurd h (hlt 4 5 (by decide))
  · exact Or.inl (ruleL_of_pm6L h)
  · exact Or.inr h

/-- Four jumps in a subgroup of order at most 31 and a pair of index `h`, with a small last class. -/
lemma avoidsTwo_of_ruleQS {n a b c d e f : ℕ} (hs : Six n [a, b, c, d, e, f])
    (hcon : ∀ t, t ∣ n → (∀ j ∈ [a, b, c, d, e, f].toFinset, t ∣ j) → t = 1)
    (ht : ruleQS n ([a, b, c, d, e, f].map (ord n)) = true) :
    AvoidsTwo n [a, b, c, d, e, f].toFinset := by
  have hn : 0 < n := by have := hs.odd; lia
  have : NeZero n := ⟨hn.ne'⟩
  simp only [List.map_cons, List.map_nil, ruleQS, ruleQ, Bool.and_eq_true, Bool.or_eq_true,
    Nat.blt_eq, Nat.ble_eq] at ht
  obtain ⟨⟨hM, ht⟩, hsz⟩ := ht
  obtain ⟨q, m, h, L, hm, hmM, hh, hcop, hhd, h9, hm31, hL, hcL, hU, hd, a1⟩ :=
    quad_split hs.good hcon hs.nodup rfl hM
  have hm0 : 0 < m := by lia
  have : NeZero m := ⟨hm0.ne'⟩
  have e1 : n / h = Nat.lcm (ord n a) (ord n b) := by rw [hh]; exact pair_order hn
  have e2 : n / (n / h) = h :=
    Nat.div_div_self (hh ▸ (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)) hn.ne'
  have e3 : n / m = q := by rw [hm]; exact Nat.mul_div_cancel _ hm0
  have hm' : m = Nat.lcm (Nat.lcm (Nat.lcm (ord n c) (ord n d)) (ord n e)) (ord n f) := hmM
  rw [← hm', e3, ← e1, e2] at ht hsz
  have hJ := hs.good
  have hno := hs.odd
  have hmo : m % 2 = 1 := Nat.odd_iff.mp ((Nat.odd_mul.mp (hm ▸ hJ.odd)).2)
  obtain ⟨S, hS, F⟩ := exists_quadColouring_le hmo h9 hm31 hL (block_bounds hm (hU.symm ▸ hJ)) hcL
  rw [← hL] at F
  obtain ⟨F⟩ := F
  rw [← hU]
  rcases ht with ⟨h17, h16⟩ | ⟨hq1, hq⟩
  · have pa := hs.bounds a (by simp)
    have pb := hs.bounds b (by simp)
    obtain ⟨g, k, a₁, b₁, hg, hgk, hk, e1, e2, hne, S', hS', ⟨F'⟩⟩ := exists_component hno a1
      pa.1 pa.2 pb.1 pb.2 (hh ▸ h16)
    have : NeZero k := ⟨by lia⟩
    have G' := F'.toBlock
    rw [← Finset.card_pair hne] at G'
    have himg : ({a₁, b₁} : Finset ℕ).image (g * ·) = {a, b} := by
      rw [Finset.image_insert, Finset.image_singleton, ← e1, ← e2]
    have hgh : g = h := hg.trans hh.symm
    rcases Nat.le_total q g with hle | hle
    · have := avoidsTwo_of_two_blocks hm hgk hS hS' F G' (by rw [himg]; exact hd) hle hk
        (by rw [hgh]; exact hsz)
      rwa [himg] at this
    · have := avoidsTwo_of_two_blocks hgk hm hS' hS G' F (by rw [himg]; exact hd.symm) hle
        (by lia) (by rw [hgh, add_comm]; exact hsz)
      rwa [himg, Finset.union_comm] at this
  · exact avoidsTwo_of_block_and_index_pair hm hq1 h9 hS F a1 hd (hU.symm ▸ hJ) hh hcop
      (Or.inl hq) hsz

theorem avoidsTwo_of_typeS {n : ℕ} {G : List (ℕ × ℕ × ℕ × ℕ × ℕ)} {W : List (ℕ × List ℕ)}
    {H : List Entry3} {L : List ℕ} (h : Six n L) (hL : L.length = 6)
    (hcon : ∀ t, t ∣ n → (∀ j ∈ L.toFinset, t ∣ j) → t = 1)
    (hlcm : (L.map (ord n)).foldl Nat.lcm 1 = n)
    (hG : ∀ K ∈ G, smallK n K = true ∧ classOK n K = true)
    (hH : ∀ y ∈ H, y.2.1.isPerm [0, 1, 2, 3, 4, 5] = true ∧ classF n (arr y.2.1 y.1) y.2.2 = true)
    (ht : typeS n G W H (L.map (ord n)) = true) : AvoidsTwo n L.toFinset := by
  simp only [typeS, ev_eq, Bool.or_eq_true, List.any_eq_true, beq_iff_eq, Nat.blt_eq,
    Bool.and_eq_true, Bool.not_eq_true'] at ht
  rcases ht with (((ht | ⟨⟨_, p⟩, -, -, hp, ht⟩) | ⟨y, hy, ht⟩) | ⟨o, -, -, ht⟩) | ⟨p, hp, ht⟩
  · rw [hlcm] at ht
    exact absurd ht (by simp)
  · obtain ⟨a, b, c, d, e, f, h', hs, ho⟩ := arr_spec h hL hp
    rw [ho] at ht
    simp only [List.map_cons, List.map_nil, ruleP, List.contains_iff_mem] at ht
    rw [hs]
    exact avoidsTwo_of_class h' (hG _ ht).2 (hG _ ht).1
  · obtain ⟨hp, hc⟩ := hH y hy
    obtain ⟨a, b, c, d, e, f, h', hs, ho⟩ := arr_spec h hL hp
    rw [ht, ho] at hc
    rw [hs]
    exact avoidsTwo_of_classF h' hc
  · exact absurd ht (count_ord_le h).not_gt
  · obtain ⟨a, b, c, d, e, f, h', hs, ho⟩ := arr_spec h hL (arrQ_perm p hp)
    rw [ho] at ht
    rw [hs] at hcon ⊢
    exact avoidsTwo_of_ruleQS h' hcon ht

/-- **From the checks to all graphs of order `n`.** If `strongCheck n D G W H` succeeds, then for all
connected `C_n(J)` with six jumps the last class can avoid any two vertices.

**検査から、位数 `n` のすべてのグラフへ。** `strongCheck n D G W H` が成功すれば、6つのジャンプを持つ
連結な `C_n(J)` のすべてで、どの2頂点も、彩色の最後の類が通らないようにできる。 -/
theorem avoidsTwo_of_strongCheck {n : ℕ} {D : List ℕ} {G : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
    {W : List (ℕ × List ℕ)} {H : List Entry3} (hx : strongCheck n D G W H = true)
    {J : Finset ℕ} (hJ : GoodJumps n J) (hcard : J.card = 6)
    (hg : Nat.gcd n (J.gcd id) = 1) : AvoidsTwo n J := by
  have hcon : ∀ t, t ∣ n → (∀ j ∈ J, t ∣ j) → t = 1 := fun t ht h =>
    Nat.dvd_one.mp (hg ▸ Nat.dvd_gcd ht (Finset.dvd_gcd fun j hj => h j hj))
  have hn : 0 < n := hJ.odd.pos
  simp only [strongCheck, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hx
  obtain ⟨⟨⟨rfl, hG⟩, hH⟩, hT⟩ := hx
  obtain ⟨e, hJL, h6, hs, hlcm⟩ := exists_sorted_six hJ hcard hcon
  have hb : ∀ i, 0 < e i ∧ 2 * e i < n := fun i =>
    h6.bounds _ (by fin_cases i <;> simp)
  rw [hJL] at hcon ⊢
  rcases of_typesAll hT hs (fun i => ord_mem_divs h6.odd (hb i).1 (hb i).2)
    (fun i => ord_pos hn) with ⟨p, hp, ht⟩ | ht
  · obtain ⟨a, b, c, d, e', f, h', hs', ho⟩ := arr_spec h6 rfl (arrL_perm p hp)
    have ht : ruleL (arr p ([e 0, e 1, e 2, e 3, e 4, e 5].map (ord n))) = true := ht
    rw [ho] at ht
    simp only [List.map_cons, List.map_nil, ruleL, Bool.and_eq_true, Nat.blt_eq] at ht
    rw [hs']
    obtain ⟨⟨t1, t2⟩, t3⟩ := ht
    simp only [ord, ← pair_order hn] at t1 t2 t3
    exact pm_case_avoids h'.good h'.nodup rfl t1 t2 t3
  · exact avoidsTwo_of_typeS h6 rfl hcon hlcm hG hH ht

end EcdCirculants
