import EcdCirculants.PackThree
import EcdCirculants.TwelvePairs
import EcdCirculants.TwelveQuad
import EcdCirculants.Instances.SmallCheck
import Mathlib.Data.ZMod.Units

/-!
# Rules for six jumps in terms of their orders

A set of six jumps of `C_n` is given as a list, and the order of the jump `j` is `n / gcd(n, j)`.
`classOK` runs `packOK` for all jumps of given orders; the first jump may be taken to be a divisor
of `n`, because a unit multiplies it there (`exists_unit_normal`).  `ecdIndexEq_of_class` and
`ecdIndexEq_of_class3` turn a successful check into the ecd index of all sets with these orders.
-/

namespace EcdCirculants

/-- The order of the jump `j`. -/
def ord (n j : ℕ) : ℕ := n / Nat.gcd n j

/-- The jumps of order `o`. -/
def jl (n o : ℕ) : List ℕ :=
  ((List.range (o / 2 + 1)).filter fun k => Nat.gcd k o == 1).map (· * (n / o))

/-- `packOK` succeeds for all jumps `a, b, c, d` of the orders `K.1, …` with `a = n / K.1`, where
the last pair generates the subgroup of order `m`. -/
def classOK (n : ℕ) (K : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  Nat.ble 7 (Nat.lcm K.1 K.2.1) && Nat.ble 7 (Nat.lcm K.2.2.1 K.2.2.2.1) &&
    Nat.ble 7 K.2.2.2.2 && (jl n K.2.1).all fun b => ev b fun b => b == n / K.1 ||
      (jl n K.2.2.1).all fun c => ev c fun c => c == n / K.1 || c == b ||
        (jl n K.2.2.2.1).all fun d => ev d fun d => d == n / K.1 || d == b || d == c ||
          (K.2.2.1 == K.2.2.2.1 && Nat.blt d c) ||
            packOK n (n / K.2.2.2.2) K.2.2.2.2 (n / K.1) b c d

/-- The conditions of `ecdIndexEq_of_pack3` for a list of six jumps. -/
def full3 (n : ℕ) : List ℕ → Bool
  | [a, b, c, d, e, f] => Nat.ble 7 (n / Nat.gcd (Nat.gcd n a) b) &&
      Nat.ble 7 (n / Nat.gcd (Nat.gcd n c) d) && Nat.ble 7 (n / Nat.gcd (Nat.gcd n e) f) &&
        pack3OK n a b c d e f
  | _ => false

/-- The list `l` in the order given by `p`. -/
def arr (p l : List ℕ) : List ℕ := p.map fun i => l.getD i 0

/-- For all jumps of the orders in `o`, the first one being `n / o₁`, one of the arrangements in
`ps` passes `full3`. -/
def class3OK (n : ℕ) (o : List ℕ) (ps : List (List ℕ)) : Bool :=
  (ps.all fun p => p.isPerm [0, 1, 2, 3, 4, 5]) &&
  match o with
  | [o₁, o₂, o₃, o₄, o₅, o₆] =>
    (jl n o₂).all fun b => ev b fun b => b == n / o₁ ||
      (jl n o₃).all fun c => ev c fun c => c == n / o₁ || c == b ||
        (jl n o₄).all fun d => ev d fun d => d == n / o₁ || d == b || d == c ||
          (jl n o₅).all fun e => ev e fun e => e == n / o₁ || e == b || e == c || e == d ||
            (jl n o₆).all fun f => ev f fun f => f == n / o₁ || f == b || f == c || f == d ||
              f == e || ps.any fun p => full3 n (arr p [n / o₁, b, c, d, e, f])
  | _ => false

/-! ### Units -/

lemma ord_pos {n j : ℕ} (hn : 0 < n) : 0 < ord n j :=
  Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hn)

lemma mem_jl {n j o : ℕ} (hn : 0 < n) (h2 : 2 * j < n) (ho : ord n j = o) :
    j ∈ jl n o := by
  have hg : 0 < Nat.gcd n j := Nat.gcd_pos_of_pos_left _ hn
  have h1 : n = Nat.gcd n j * o := by
    rw [← ho]; exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have ho0 : 0 < o := ho ▸ ord_pos hn
  have hq : n / o = Nat.gcd n j := by
    conv_lhs => rw [h1]
    exact Nat.mul_div_cancel _ ho0
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_right n j
  refine List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_range.mpr ?_, ?_⟩, ?_⟩
  · have h3 : Nat.gcd n j * (2 * k) < Nat.gcd n j * o := by
      rw [← h1, show Nat.gcd n j * (2 * k) = 2 * (Nat.gcd n j * k) by ring, ← hk]; exact h2
    have := Nat.lt_of_mul_lt_mul_left h3
    lia
  · have h3 : Nat.gcd n j * Nat.gcd o k = Nat.gcd n j * 1 := by
      rw [← Nat.gcd_mul_left, ← h1, ← hk, mul_one]
    rw [beq_iff_eq, Nat.gcd_comm]
    exact Nat.eq_of_mul_eq_mul_left hg h3
  · simp only [hq]; rw [mul_comm]; exact hk.symm

lemma nm_spec {n u j : ℕ} (hno : n % 2 = 1) (hu : Nat.Coprime u n) (h0 : 0 < j) (h2 : 2 * j < n) :
    0 < nm n (u * j) ∧ 2 * nm n (u * j) < n ∧ Nat.gcd n (nm n (u * j)) = Nat.gcd n j := by
  have hn : 0 < n := by lia
  have hg : Nat.gcd n (u * j) = Nat.gcd n j := Nat.Coprime.gcd_mul_left_cancel_right j hu
  have hr := Nat.mod_lt (u * j) hn
  have hg' : Nat.gcd n (u * j % n) = Nat.gcd n j := by
    rw [← hg, Nat.gcd_comm n (u * j % n), ← Nat.gcd_rec]
  have hr0 : 0 < u * j % n := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.gcd_zero_right] at hg'
    have := Nat.le_of_dvd h0 (hg' ▸ Nat.gcd_dvd_right n j)
    lia
  unfold nm
  refine ⟨by lia, by lia, ?_⟩
  rcases min_choice (u * j % n) (n - u * j % n) with h | h <;> rw [h]
  · exact hg'
  · rw [Nat.gcd_self_sub_right hr.le]; exact hg'

lemma nm_inj {n u i j : ℕ} (hu : Nat.Coprime u n) (hi : 0 < i) (hi2 : 2 * i < n)
    (hj2 : 2 * j < n) (h : nm n (u * i) = nm n (u * j)) : i = j := by
  have hn : 0 < n := by lia
  have hcan : ∀ x y : ZMod n, (u : ZMod n) * x = u * y → x = y := fun x y h => by
    linear_combination (u : ZMod n)⁻¹ * h - (x - y) * ZMod.coe_mul_inv_eq_one u hu
  have h1 := nm_cast hn (u * i)
  have h2 := nm_cast hn (u * j)
  rw [h] at h1
  push_cast at h1 h2
  have : ((i : ℕ) : ZMod n) = j ∨ ((i : ℕ) : ZMod n) = -(j : ZMod n) := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1] at h2
    · exact Or.inl (hcan _ _ h2)
    · exact Or.inr (hcan _ _ (by linear_combination h2))
    · exact Or.inr (hcan _ _ (by linear_combination -h2))
    · exact Or.inl (hcan _ _ (by linear_combination -h2))
  rcases this with h | h
  · have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
    rwa [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)] at this
  · exfalso
    have h3 : ((i + j : ℕ) : ZMod n) = 0 := by push_cast; rw [h]; ring
    have := Nat.le_of_dvd (by lia) ((ZMod.natCast_eq_zero_iff _ _).mp h3)
    lia

/-- A unit maps the jump `a` to the divisor `gcd(n, a)` of `n`. -/
lemma exists_unit_normal {n a : ℕ} (hno : n % 2 = 1) (h0 : 0 < a) (h2 : 2 * a < n) :
    ∃ u, Nat.Coprime u n ∧ nm n (u * a) = n / ord n a := by
  have hn : 0 < n := by lia
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨d, hd, u, hu, ha⟩ := ZMod.eq_unit_mul_divisor (a : ZMod n)
  obtain ⟨v, rfl⟩ := hu
  have hv := ZMod.val_coe_unit_coprime v⁻¹
  refine ⟨((v⁻¹ : (ZMod n)ˣ) : ZMod n).val, hv, ?_⟩
  set w := ((v⁻¹ : (ZMod n)ˣ) : ZMod n).val with hw
  have h1 : ((w * a : ℕ) : ZMod n) = (d : ZMod n) := by
    push_cast
    rw [hw, ZMod.natCast_zmod_val, ha, ← mul_assoc, Units.inv_mul, one_mul]
  have hs := nm_spec hno hv h0 h2
  have hmod : w * a % n = d % n := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1
  have hdn : d < n := by
    refine lt_of_le_of_ne (Nat.le_of_dvd hn hd) fun h => ?_
    have h3 := hs.1
    unfold nm at h3
    rw [hmod, h, Nat.mod_self] at h3
    simp at h3
  have hd2 : 2 * d < n := by
    obtain ⟨c, hc⟩ := hd
    have : c ≠ 1 := fun h => by rw [h, mul_one] at hc; lia
    have h0 : c ≠ 0 := fun h => by rw [h, mul_zero] at hc; lia
    have h3 := Nat.mul_le_mul_left d (show 2 ≤ c by lia)
    lia
  have hnm : nm n (w * a) = d := by
    unfold nm; rw [hmod, Nat.mod_eq_of_lt hdn]; lia
  have hgd : Nat.gcd n a = d := by
    have h3 := hs.2.2
    rw [hnm] at h3
    rw [← h3]; exact Nat.gcd_eq_right hd
  rw [hnm, ord, Nat.div_div_self (Nat.gcd_dvd_left _ _) hn.ne', hgd]

lemma ecdIndexEq_of_map {n u k : ℕ} (hn : 0 < n) (hu : Nat.Coprime u n) {L : List ℕ}
    (h : EcdIndexEq (C n (L.map fun j => nm n (u * j)).toFinset) k) :
    EcdIndexEq (C n L.toFinset) k := by
  refine ecdIndexEq_of_unitB (u := u) hn ?_ h
  simp only [unitB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true,
    List.contains_iff_mem, List.mem_map]
  refine ⟨⟨hu, ?_⟩, fun j hj => ⟨j, hj, rfl⟩⟩
  rintro r ⟨j, hj, rfl⟩
  exact ⟨j, hj, rfl⟩

/-- Six jumps as a list. -/
structure Six (n : ℕ) (L : List ℕ) : Prop where
  odd : n % 2 = 1
  nodup : L.Nodup
  bounds : ∀ j ∈ L, 0 < j ∧ 2 * j < n

lemma Six.good {n : ℕ} {L : List ℕ} (h : Six n L) : GoodJumps n L.toFinset :=
  ⟨Nat.odd_iff.mpr h.odd, fun j hj => (h.bounds j (List.mem_toFinset.mp hj)).1,
    fun j hj => (h.bounds j (List.mem_toFinset.mp hj)).2⟩

lemma Six.map {n u : ℕ} {L : List ℕ} (h : Six n L) (hu : Nat.Coprime u n) :
    Six n (L.map fun j => nm n (u * j)) := by
  refine ⟨h.odd, ?_, fun j hj => ?_⟩
  · refine List.Nodup.map_on (fun x hx y hy hxy => ?_) h.nodup
    exact nm_inj hu (h.bounds x hx).1 (h.bounds x hx).2 (h.bounds y hy).2 hxy
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    have := nm_spec h.odd hu (h.bounds i hi).1 (h.bounds i hi).2
    exact ⟨this.1, this.2.1⟩

lemma Six.ord_map {n u : ℕ} {L : List ℕ} (h : Six n L) (hu : Nat.Coprime u n) {j : ℕ}
    (hj : j ∈ L) : ord n (nm n (u * j)) = ord n j := by
  unfold ord
  rw [(nm_spec h.odd hu (h.bounds j hj).1 (h.bounds j hj).2).2.2]

/-- The set of six jumps as three pairs. -/
lemma six_union (a b c d e f : ℕ) :
    [a, b, c, d, e, f].toFinset = {e, f} ∪ ({a, b} ∪ {c, d}) := by
  ext x
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton]
  tauto

lemma six_disjoint {a b c d e f : ℕ} (h : [a, b, c, d, e, f].Nodup) :
    a ≠ b ∧ c ≠ d ∧ e ≠ f ∧ Disjoint ({a, b} : Finset ℕ) {c, d} ∧
      Disjoint ({e, f} : Finset ℕ) ({a, b} ∪ {c, d}) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at h
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3⟩, ⟨d1, d2⟩, e1⟩ := h
  exact ⟨a1, c1, e1, pairs_disjoint a2 a3 b1 b2, Finset.disjoint_union_right.mpr
    ⟨(pairs_disjoint a4 a5 b3 b4).symm, (pairs_disjoint c2 c3 d1 d2).symm⟩⟩

lemma Six.perm {n : ℕ} {L L' : List ℕ} (h : Six n L) (hp : L'.Perm L) : Six n L' :=
  ⟨h.odd, hp.nodup_iff.mpr h.nodup, fun j hj => h.bounds j (hp.mem_iff.mp hj)⟩

lemma toFinset_perm {L L' : List ℕ} (hp : L'.Perm L) : L'.toFinset = L.toFinset :=
  List.toFinset_eq_of_perm _ _ hp

/-- `packOK` for a list of six jumps. -/
lemma ecdIndexEq_of_pack_list {n a b c d e f m : ℕ} (h : Six n [a, b, c, d, e, f])
    (h1 : 7 ≤ Nat.lcm (ord n a) (ord n b)) (h2 : 7 ≤ Nat.lcm (ord n c) (ord n d))
    (h3 : 7 ≤ m) (hm : Nat.lcm (ord n e) (ord n f) = m) (hp : packOK n (n / m) m a b c d = true) :
    EcdIndexEq (C n [a, b, c, d, e, f].toFinset) 7 := by
  have hn : 0 < n := by have := h.odd; lia
  obtain ⟨hab, hcd, hef, d1, d2⟩ := six_disjoint h.nodup
  simp only [ord, ← pair_order hn] at h1 h2 hm
  have hg : Nat.gcd (Nat.gcd n e) f = n / m := by
    rw [← hm, Nat.div_div_self ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)) hn.ne']
  exact ecdIndexEq_of_pack h.good (six_union _ _ _ _ _ _) hab hcd hef d1 d2 h1 h2 (hm ▸ h3)
    (by rw [hm, hg]; exact hp)

/-- All sets of six jumps whose orders belong to a class that passes `classOK`. -/
theorem ecdIndexEq_of_class {n a b c d e f : ℕ} (h : Six n [a, b, c, d, e, f])
    (hK : classOK n (ord n a, ord n b, ord n c, ord n d, Nat.lcm (ord n e) (ord n f)) = true) :
    EcdIndexEq (C n [a, b, c, d, e, f].toFinset) 7 := by
  have hn : 0 < n := by have := h.odd; lia
  have ha := h.bounds a (by simp)
  obtain ⟨u, hu, hua⟩ := exists_unit_normal h.odd ha.1 ha.2
  refine ecdIndexEq_of_map hn hu ?_
  have h' := h.map hu
  have oa := h.ord_map hu (j := a) (by simp)
  have ob := h.ord_map hu (j := b) (by simp)
  have oc := h.ord_map hu (j := c) (by simp)
  have od := h.ord_map hu (j := d) (by simp)
  have oe := h.ord_map hu (j := e) (by simp)
  have of := h.ord_map hu (j := f) (by simp)
  rw [← oa] at hua
  rw [← oa, ← ob, ← oc, ← od, ← oe, ← of] at hK
  simp only [List.map_cons, List.map_nil] at h' ⊢
  generalize nm n (u * a) = a at *
  generalize nm n (u * b) = b at *
  generalize nm n (u * c) = c at *
  generalize nm n (u * d) = d at *
  generalize nm n (u * e) = e at *
  generalize nm n (u * f) = f at *
  have hb := h'.bounds b (by simp)
  have hc := h'.bounds c (by simp)
  have hd := h'.bounds d (by simp)
  have mb := mem_jl hn hb.2 rfl
  have mc := mem_jl hn hc.2 rfl
  have md := mem_jl hn hd.2 rfl
  have hnd := h'.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3⟩, ⟨d1, d2⟩, e1⟩ := hnd
  simp only [classOK, ev_eq, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, Nat.blt_eq, ← hua] at hK
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k⟩ := hK
  have k := (k b mb).resolve_left (Ne.symm a1)
  by_cases hs : ord n c = ord n d ∧ d < c
  · have md' : d ∈ jl n (ord n c) := hs.1 ▸ md
    have mc' : c ∈ jl n (ord n d) := hs.1 ▸ mc
    have k := (k d md').resolve_left (by rintro (h | h); exacts [a3 h.symm, b2 h.symm])
    have k := (k c mc').resolve_left (by
      rintro (((h | h) | h) | ⟨-, h⟩); exacts [a2 h.symm, b1 h.symm, c1 h, by lia])
    have hp : [a, b, d, c, e, f].Perm [a, b, c, d, e, f] :=
      ((List.Perm.swap c d [e, f]).cons b).cons a
    rw [← toFinset_perm hp]
    exact ecdIndexEq_of_pack_list (h'.perm hp) k1 (by rw [Nat.lcm_comm]; exact k2) k3 rfl k
  · have k := (k c mc).resolve_left (by rintro (h | h); exacts [a2 h.symm, b1 h.symm])
    have k := (k d md).resolve_left (by
      rintro (((h | h) | h) | h); exacts [a3 h.symm, b2 h.symm, c1 h.symm, hs h])
    exact ecdIndexEq_of_pack_list h' k1 k2 k3 rfl k

/-! ### Rearranging a list -/

lemma arr_perm {p L : List ℕ} (hp : p.isPerm [0, 1, 2, 3, 4, 5] = true) (hL : L.length = 6) :
    (arr p L).Perm L := by
  have h1 := (List.isPerm_iff.mp hp).map fun i => L.getD i 0
  match L, hL with
  | [a, b, c, d, e, f], _ => exact h1

lemma arr_map {p L : List ℕ} (g : ℕ → ℕ) (hp : p.isPerm [0, 1, 2, 3, 4, 5] = true)
    (hL : L.length = 6) : arr p (L.map g) = (arr p L).map g := by
  unfold arr
  rw [List.map_map]
  refine List.map_congr_left fun i hi => ?_
  have hi := (List.isPerm_iff.mp hp).mem_iff.mp hi
  match L, hL with
  | [a, b, c, d, e, f], _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

lemma ecdIndexEq_of_full3 {n : ℕ} {L : List ℕ} (h : Six n L) (hf : full3 n L = true) :
    EcdIndexEq (C n L.toFinset) 7 := by
  unfold full3 at hf
  split at hf
  · next a b c d e f =>
    simp only [Bool.and_eq_true, Nat.ble_eq] at hf
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hf
    obtain ⟨hab, hcd, hef, d1, d2⟩ := six_disjoint h.nodup
    exact ecdIndexEq_of_pack3 h.good (six_union _ _ _ _ _ _) hab hcd hef d1 d2 h1 h2 h3 h4
  · exact absurd hf (by simp)

/-- All sets of six jumps whose orders pass `class3OK`. -/
theorem ecdIndexEq_of_class3 {n a b c d e f : ℕ} {ps : List (List ℕ)}
    (h : Six n [a, b, c, d, e, f])
    (hK : class3OK n ([a, b, c, d, e, f].map (ord n)) ps = true) :
    EcdIndexEq (C n [a, b, c, d, e, f].toFinset) 7 := by
  have hn : 0 < n := by have := h.odd; lia
  have ha := h.bounds a (by simp)
  obtain ⟨u, hu, hua⟩ := exists_unit_normal h.odd ha.1 ha.2
  refine ecdIndexEq_of_map hn hu ?_
  have h' := h.map hu
  have hoo : ([a, b, c, d, e, f].map fun j => nm n (u * j)).map (ord n) =
      [a, b, c, d, e, f].map (ord n) := by
    rw [List.map_map]
    exact List.map_congr_left fun j hj => h.ord_map hu hj
  rw [← hoo] at hK
  rw [← h.ord_map hu (j := a) (by simp)] at hua
  simp only [List.map_cons, List.map_nil] at h' hK ⊢
  generalize nm n (u * a) = a at *
  generalize nm n (u * b) = b at *
  generalize nm n (u * c) = c at *
  generalize nm n (u * d) = d at *
  generalize nm n (u * e) = e at *
  generalize nm n (u * f) = f at *
  have mem : ∀ j ∈ [a, b, c, d, e, f], j ∈ jl n (ord n j) := fun j hj =>
    mem_jl hn (h'.bounds j hj).2 rfl
  have hnd := h'.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3⟩, ⟨d1, d2⟩, e1⟩ := hnd
  simp only [class3OK, ev_eq, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    ← hua] at hK
  obtain ⟨hps, k⟩ := hK
  have k := (k b (mem b (by simp))).resolve_left (Ne.symm a1)
  have k := (k c (mem c (by simp))).resolve_left (by
    rintro (h | h); exacts [a2 h.symm, b1 h.symm])
  have k := (k d (mem d (by simp))).resolve_left (by
    rintro ((h | h) | h); exacts [a3 h.symm, b2 h.symm, c1 h.symm])
  have k := (k e (mem e (by simp))).resolve_left (by
    rintro (((h | h) | h) | h); exacts [a4 h.symm, b3 h.symm, c2 h.symm, d1 h.symm])
  have k := (k f (mem f (by simp))).resolve_left (by
    rintro ((((h | h) | h) | h) | h)
    exacts [a5 h.symm, b4 h.symm, c3 h.symm, d2 h.symm, e1 h.symm])
  obtain ⟨p, hp, hf⟩ := List.any_eq_true.mp k
  have hperm := arr_perm (L := [a, b, c, d, e, f]) (hps p hp) rfl
  rw [← toFinset_perm hperm]
  exact ecdIndexEq_of_full3 (h'.perm hperm) hf

end EcdCirculants
