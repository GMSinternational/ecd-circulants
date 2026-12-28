import EcdCirculants.OrderRule
import EcdCirculants.StrongThreeRules

/-!
# A block in a small subgroup and pairs placed by first fit modulo `q`

`n = q m`.  `sparseOK n q R` places the 4-cycles of the pairs in `R` one after another, always at the
first position where no vertex is used twice and every residue class modulo `q` keeps at most two
vertices, and checks that fewer than `q / 2` classes are met.  Together with a block in the subgroup of
order `m` that has the property `AvoidsTwo`, all jumps then have the property (`avoidsTwo_of_sparseOK`).
-/

namespace EcdCirculants

/-- First fit for all pairs of a list. -/
def placeList (n q D : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Option (ℕ × ℕ)
  | [], o, C => some (o, C)
  | (a, b) :: R, o, C => ev (Nat.gcd (Nat.gcd n a) b) fun h => ev (Nat.div n h) fun k =>
    cond (Nat.ble 7 k)
      (match placeAll n q D h a b k h o C with
      | none => none
      | some st => ev st.1 fun o => ev st.2 fun C => placeList n q D R o C) none

/-- The number of nonzero digits of `C` in base 256 among the first `k`. -/
def metCount (C : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => Nat.add (cond (Nat.beq (Nat.land (Nat.shiftRight C (Nat.mul 8 k)) 255) 0) 0 1)
      (metCount C k)

/-- The 4-cycles of the pairs `R` can be placed by first fit modulo `q`, on fewer than `q / 2` classes
with at most two vertices each. -/
def sparseOK (n q : ℕ) (R : List (ℕ × ℕ)) : Bool :=
  match placeList n q 2 R 0 0 with
  | none => false
  | some st => ev st.2 fun C => Nat.blt (Nat.mul 2 (metCount C q)) q

/-- The jumps of a list of pairs. -/
def pairSet (R : List (ℕ × ℕ)) : Finset ℕ := (R.flatMap fun x => [x.1, x.2]).toFinset

lemma pairSet_cons (a b : ℕ) (R : List (ℕ × ℕ)) : pairSet ((a, b) :: R) = {a, b} ∪ pairSet R := by
  ext x; simp [pairSet]

lemma placeList_spec {n q D : ℕ} [NeZero n] (hno : n % 2 = 1) (hD : D ≤ 255) :
    ∀ {R : List (ℕ × ℕ)} {o C : ℕ} {z : ℕ × ℕ} {P : Finset ℕ}, Accounts q D o C P →
      placeList n q D R o C = some z → (R.flatMap fun x => [x.1, x.2]).Nodup →
        (∀ j ∈ pairSet R, 0 < j ∧ 2 * j < n) →
          ∃ Q : Finset ℕ, Disjoint Q P ∧ Accounts q D z.1 z.2 (Q ∪ P) ∧
            Nonempty (BlockColouring n (pairSet R) (pairSet R).card
              (Finset.univ.filter fun w : ZMod n => w.val ∈ Q))
  | [], o, C, z, P, hP, h, _, _ => by
    obtain rfl := Option.some.inj h
    refine ⟨∅, by simp, by simpa using hP, ?_⟩
    obtain ⟨F⟩ := nonempty_blockColouring_empty n
    exact ⟨F.mono (Finset.empty_subset _)⟩
  | (a, b) :: R, o, C, z, P, hP, h, hnd, hb => by
    classical
    simp only [placeList, ev_eq] at h
    cases h7 : Nat.ble 7 (Nat.div n (Nat.gcd (Nat.gcd n a) b)) with
    | false => rw [h7] at h; exact absurd h (by simp)
    | true =>
      rw [h7] at h
      simp only [cond_true] at h
      split at h
      · exact absurd h (by simp)
      next st hst =>
      rw [List.flatMap_cons, List.nodup_append] at hnd
      obtain ⟨n1, n2, n3⟩ := hnd
      have hab : a ≠ b := by simpa using n1
      rw [pairSet_cons] at hb ⊢
      have pa := hb a (by simp)
      have pb := hb b (by simp)
      obtain ⟨t, Q₁, hQ₁, hd₁, hA₁⟩ := placeAll_spec hD hP hst
      obtain ⟨Q₂, hd₂, hA₂, ⟨G⟩⟩ := placeList_spec hno hD hA₁ h n2
        fun j hj => hb j (Finset.mem_union_right _ hj)
      obtain ⟨F⟩ := exists_placed_pair hno hab pa.1 pa.2 pb.1 pb.2 (Nat.le_of_ble_eq_true h7) t hQ₁
      rw [Finset.disjoint_union_right] at hd₂
      have hd : Disjoint ({a, b} : Finset ℕ) (pairSet R) := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        have h1 : x ∈ [a, b] := by simpa using hx
        exact n3 x h1 x (List.mem_toFinset.mp hx') rfl
      refine ⟨Q₂ ∪ Q₁, Finset.disjoint_union_left.mpr ⟨hd₂.2, hd₁⟩,
        by rw [Finset.union_assoc]; exact hA₂, ?_⟩
      have H := F.union G hd (Finset.disjoint_filter.mpr fun w _ hw hw' =>
        Finset.disjoint_left.mp hd₂.1 hw' hw)
      rw [Finset.card_union_of_disjoint hd, Finset.card_pair hab]
      refine ⟨H.mono fun w hw => ?_⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact hw.symm

lemma metCount_eq (C : ℕ) : ∀ k, metCount C k = ((Finset.range k).filter fun r => dg C r ≠ 0).card
  | 0 => by simp [metCount]
  | k + 1 => by
    rw [Finset.range_add_one, Finset.filter_insert]
    unfold metCount
    rw [dg_eq, metCount_eq C k]
    cases h : Nat.beq (dg C k) 0 with
    | true =>
      have h0 : dg C k = 0 := Nat.eq_of_beq_eq_true h
      rw [if_neg (by simp [h0])]
      exact Nat.zero_add _
    | false =>
      have h0 : dg C k ≠ 0 := fun h0 => by rw [h0] at h; exact absurd h (by decide)
      rw [if_pos h0, Finset.card_insert_of_notMem (by simp)]
      exact Nat.add_comm _ _

lemma exists_two_of_card_le {α : Type} [DecidableEq α] (d : α) {s : Finset α} (h : s.card ≤ 2) :
    ∃ y z, ∀ w ∈ s, w = y ∨ w = z := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · exact ⟨d, d, fun w hw => absurd hw (Finset.notMem_empty w)⟩
  by_cases h1 : ∃ z ∈ s, z ≠ y
  · obtain ⟨z, hz, hzy⟩ := h1
    refine ⟨y, z, fun w hw => ?_⟩
    by_contra hc
    rw [not_or] at hc
    exact absurd (Finset.two_lt_card_iff.mpr
      ⟨y, z, w, hy, hz, hw, hzy.symm, Ne.symm hc.1, Ne.symm hc.2⟩) (not_lt.mpr h)
  · exact ⟨y, y, fun w hw => Or.inl (by_contra fun hne => h1 ⟨w, hw, hne⟩)⟩

/-- **A block in a small subgroup and pairs placed by first fit.** Let `n = q m`, let `C_m(L)` have the
property `AvoidsTwo`, and let the other jumps be the pairs in `R`. If `sparseOK` succeeds, the set of all
jumps has the property. -/
theorem avoidsTwo_of_sparseOK {n q m : ℕ} (hn : n = q * m) {L : Finset ℕ} (hL : AvoidsTwo m L)
    {R : List (ℕ × ℕ)} (hnd : (R.flatMap fun x => [x.1, x.2]).Nodup)
    (hd : Disjoint (L.image (q * ·)) (pairSet R)) (hJ : GoodJumps n (L.image (q * ·) ∪ pairSet R))
    (h : sparseOK n q R = true) : AvoidsTwo n (L.image (q * ·) ∪ pairSet R) := by
  classical
  have hno : n % 2 = 1 := Nat.odd_iff.mp hJ.odd
  have : NeZero n := ⟨by lia⟩
  have : NeZero m := ⟨fun h => NeZero.ne n (by simp [hn, h])⟩
  have hq : 0 < q := Nat.pos_of_ne_zero fun h => NeZero.ne n (by simp [hn, h])
  have : NeZero q := ⟨hq.ne'⟩
  unfold sparseOK at h
  split at h
  · exact absurd h (by simp)
  next st hst =>
  rw [ev_eq, metCount_eq, Nat.blt_eq] at h
  obtain ⟨Q, -, hA, ⟨G⟩⟩ := placeList_spec hno (by norm_num) (accounts_zero q 2) hst hnd
    fun j hj => ⟨hJ.pos j (Finset.mem_union_right _ hj), hJ.lt j (Finset.mem_union_right _ hj)⟩
  rw [Finset.union_empty] at hA
  let H : Finset (ZMod q) :=
    ((Finset.range q).filter fun r => dg st.2 r ≠ 0).image fun r : ℕ => (r : ZMod q)
  refine avoidsTwo_of_sparse hn hL G hd (fun r => ?_) H (fun w hw => ?_)
    (lt_of_le_of_lt (Nat.mul_le_mul_left 2 Finset.card_image_le) h)
  · -- at most two vertices in a class
    have h1 := (hA.2 r).1.trans (hA.2 r).2
    have h2 : ((Finset.univ.filter fun w : ZMod n => w.val ∈ Q).filter
        fun w => w.val % q = r).card ≤ 2 := by
      refine le_trans (Finset.card_le_card_of_injOn ZMod.val (fun w hw => ?_)
        fun x _ y _ hxy => ZMod.val_injective n hxy) h1
      obtain ⟨hw, hr⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).2, hr⟩
    obtain ⟨y, z, h3⟩ := exists_two_of_card_le (0 : ZMod n) h2
    exact ⟨y, z, fun w hw hr => h3 w (Finset.mem_filter.mpr ⟨hw, hr⟩)⟩
  · have hw := (Finset.mem_filter.mp hw).2
    have h1 := (hA.2 (w.val % q)).1
    have h2 : 0 < (Q.filter fun p => p % q = w.val % q).card :=
      Finset.card_pos.mpr ⟨w.val, Finset.mem_filter.mpr ⟨hw, rfl⟩⟩
    refine Finset.mem_image.mpr ⟨w.val % q, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq), by lia⟩, ?_⟩
    rw [ZMod.natCast_mod]

/-! ### All jumps of given orders -/

/-- `f` for all lists `js.reverse ++ acc` of distinct jumps, where the jumps `js` have the orders `os`. -/
def sweepJ (n : ℕ) (f : List ℕ → Bool) : List ℕ → List ℕ → Bool
  | [], acc => f acc
  | o :: os, acc => (jl n o).all fun j => ev j fun j => acc.elem j || sweepJ n f os (j :: acc)

/-- A list as a list of pairs. -/
def toPairs : List ℕ → List (ℕ × ℕ)
  | a :: b :: l => (a, b) :: toPairs l
  | _ => []

/-- `sparseOK` for all jumps whose orders, in reverse, are `K.2`, next to a block in the subgroup of order
`K.1`. The jump of the first order in `K.2` is a divisor of `n`. -/
def classSparse (n : ℕ) (K : ℕ × List ℕ) : Bool :=
  !Nat.beq K.1 5 && match K.2 with
    | [] => false
    | o :: os => ev (n / K.1) fun q => sweepJ n (fun l => sparseOK n q (toPairs l)) os [n / o]

lemma sweepJ_spec {n : ℕ} (hn : 0 < n) {f : List ℕ → Bool} : ∀ {os acc : List ℕ},
    sweepJ n f os acc = true → ∀ js : List ℕ, js.map (ord n) = os → (∀ j ∈ js, 2 * j < n) →
      (js.reverse ++ acc).Nodup → f (js.reverse ++ acc) = true
  | [], acc, h, js, hjs, _, _ => by
    obtain rfl := List.map_eq_nil_iff.mp hjs
    exact h
  | o :: os, acc, h, [], hjs, _, _ => by simp at hjs
  | o :: os, acc, h, j :: js, hjs, hb, hnd => by
    rw [List.map_cons, List.cons.injEq] at hjs
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at hnd ⊢
    simp only [sweepJ, ev_eq, List.all_eq_true, Bool.or_eq_true] at h
    have hj : j ∉ acc := by
      have h1 := (List.nodup_append.mp hnd).2.1
      exact (List.nodup_cons.mp h1).1
    have h1 := (h j (mem_jl hn (hb j (by simp)) hjs.1)).resolve_left
      fun h2 => hj (List.elem_iff.mp h2)
    exact sweepJ_spec hn h1 js hjs.2 (fun i hi => hb i (List.mem_cons_of_mem _ hi)) hnd

lemma toPairs_flatMap : ∀ {k : ℕ} {l : List ℕ}, l.length = 2 * k →
    ((toPairs l).flatMap fun x => [x.1, x.2]) = l
  | 0, l, h => by
    obtain rfl := List.length_eq_zero_iff.mp h
    rfl
  | k + 1, [], h => by simp at h
  | k + 1, [_], h => by simp at h; lia
  | k + 1, a :: b :: l, h => by
    have h1 : l.length = 2 * k := by simp at h; lia
    rw [toPairs, List.flatMap_cons, toPairs_flatMap h1]
    rfl

/-- **All sets of `2 r` jumps with given orders.** Let the property `AvoidsTwo` be known for `2 s < 2 r`
jumps. Let the last `2 (r - p)` jumps of `l` generate the subgroup of order `K.1`, and let `K.2` be the
orders of the first `2 p` jumps, in reverse. If `K` passes `classSparse`, the jumps have the property. -/
theorem avoidsTwo_of_classSparse {n p r : ℕ} {l : List ℕ} (hs : Six n l) (hl : l.length = 2 * r)
    (hpr : p ≤ r) (hp : 0 < p) (IH : ∀ s, 0 < s → s < r → StrongFor s)
    (h : classSparse n (((l.map (ord n)).drop (2 * p)).foldr Nat.lcm 1,
      ((l.map (ord n)).take (2 * p)).reverse) = true) : AvoidsTwo n l.toFinset := by
  classical
  have hn : 0 < n := by have := hs.odd; lia
  -- multiply such that jump `2 p - 1` becomes a divisor of `n`
  have hz : 2 * p - 1 < l.length := by lia
  have hzb := hs.bounds _ (List.getElem_mem hz)
  obtain ⟨u, hu, hua⟩ := exists_unit_normal hs.odd hzb.1 hzb.2
  refine avoidsTwo_of_map hs hu ?_
  have hs' := hs.map hu
  have hoo : (l.map fun j => nm n (u * j)).map (ord n) = l.map (ord n) := by
    rw [List.map_map]
    exact List.map_congr_left fun j hj => hs.ord_map hu hj
  have hz' : ∃ h : 2 * p - 1 < (l.map fun j => nm n (u * j)).length,
      (l.map fun j => nm n (u * j))[2 * p - 1] =
        n / ord n (l.map fun j => nm n (u * j))[2 * p - 1] := by
    refine ⟨by rw [List.length_map]; exact hz, ?_⟩
    simp only [List.getElem_map]
    rw [hs.ord_map hu (List.getElem_mem hz)]
    exact hua
  rw [← hoo] at h
  have hl' : (l.map fun j => nm n (u * j)).length = 2 * r := by rw [List.length_map, hl]
  generalize (l.map fun j => nm n (u * j)) = l' at *
  -- the first `2 p` jumps
  obtain ⟨js, z, hjz⟩ : ∃ (js : List ℕ) (z : ℕ), l'.take (2 * p) = js.reverse ++ [z] := by
    have h1 : l'.take (2 * p) ≠ [] := fun h0 => by
      have := congrArg List.length h0
      rw [List.length_take, List.length_nil] at this
      lia
    exact ⟨(l'.take (2 * p)).dropLast.reverse, (l'.take (2 * p)).getLast h1, by
      rw [List.reverse_reverse, List.dropLast_append_getLast]⟩
  have hjl : js.length + 1 = 2 * p := by
    have := congrArg List.length hjz
    rw [List.length_take, List.length_append, List.length_reverse, List.length_singleton] at this
    lia
  have hzz : z = n / ord n z := by
    obtain ⟨_, hz'⟩ := hz'
    have h1 : l'[2 * p - 1]'(by lia) = z := by
      have h2 : (l'.take (2 * p))[2 * p - 1]'(by rw [List.length_take]; lia) = z := by
        simp only [hjz]
        rw [List.getElem_append_right (by rw [List.length_reverse]; lia)]
        simp
      rw [List.getElem_take] at h2
      exact h2
    rw [h1] at hz'
    exact hz'
  have hsub : ∀ j ∈ js.reverse ++ [z], j ∈ l' := fun j hj => List.mem_of_mem_take (hjz ▸ hj)
  have htn : (js.reverse ++ [z]).Nodup := hjz ▸ hs'.nodup.sublist (List.take_sublist _ _)
  -- the block in the small subgroup
  set T := (l'.drop (2 * p)).toFinset with hT
  have hTs : T ⊆ l'.toFinset := fun x hx =>
    List.mem_toFinset.mpr (List.mem_of_mem_drop (List.mem_toFinset.mp hx))
  have hgo : ((l'.map (ord n)).drop (2 * p)).foldr Nat.lcm 1 = genOrder n T := by
    rw [hT, genOrder_toFinset hn, List.map_drop]
  have hto : ((l'.map (ord n)).take (2 * p)).reverse = ord n z :: js.map (ord n) := by
    rw [← List.map_take, hjz, List.map_append, List.reverse_append, List.map_reverse,
      List.reverse_reverse]
    rfl
  rw [hgo, hto] at h
  simp only [classSparse, ev_eq, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h5, h⟩ := h
  rw [← hzz] at h
  have hsp := sweepJ_spec hn h js rfl
    (fun j hj => (hs'.bounds j (hsub j (by simp [hj]))).2) htn
  have hJ := hs'.good
  obtain ⟨L, hLT, hLav⟩ := exists_sub_block (n := n) (s := r - p) (T := T)
    ⟨hJ.odd, fun j hj => hJ.pos j (hTs hj), fun j hj => hJ.lt j (hTs hj)⟩
    (by rw [hT, List.toFinset_card_of_nodup (hs'.nodup.sublist (List.drop_sublist _ _)),
          List.length_drop, hl']; lia)
    (fun h0 => by rw [h0] at h5; exact absurd h5 (by decide)) fun h0 => IH _ h0 (by lia)
  have hnm : n = Nat.gcd n (T.gcd id) * genOrder n T :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hqe : n / genOrder n T = Nat.gcd n (T.gcd id) :=
    Nat.div_div_self (Nat.gcd_dvd_left _ _) hn.ne'
  rw [hqe] at hsp
  have hfl : ((toPairs (js.reverse ++ [z])).flatMap fun x => [x.1, x.2]) = js.reverse ++ [z] :=
    toPairs_flatMap (k := p) (by simp; lia)
  have hps : pairSet (toPairs (js.reverse ++ [z])) = (l'.take (2 * p)).toFinset := by
    unfold pairSet; rw [hfl, hjz]
  have hall : L.image (Nat.gcd n (T.gcd id) * ·) ∪ pairSet (toPairs (js.reverse ++ [z])) =
      l'.toFinset := by
    rw [hLT, hps, hT, Finset.union_comm, ← List.toFinset_append, List.take_append_drop]
  have := avoidsTwo_of_sparseOK hnm hLav (R := toPairs (js.reverse ++ [z])) (by rw [hfl]; exact htn)
    (by
      rw [hLT, hps, hT, Finset.disjoint_left]
      intro x hx hx'
      exact List.disjoint_of_nodup_append (by rw [List.take_append_drop]; exact hs'.nodup)
        (List.mem_toFinset.mp hx') (List.mem_toFinset.mp hx))
    (by rw [hall]; exact hJ) hsp
  rwa [hall] at this

end EcdCirculants
