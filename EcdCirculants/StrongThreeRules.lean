import EcdCirculants.StrongThreeLarge
import EcdCirculants.TwelveCover

/-!
# The property `AvoidsTwo` for six jumps in terms of their orders

The rules of `TwelveRules.lean` with the property `AvoidsTwo`.  `avoidsTwo_of_class`: the classes of
`classOK`, if the last class of the colouring has fewer than `n / 2` vertices.  `avoidsTwo_of_classF`:
the 4-cycles of all three pairs are placed by first fit, and for every `d` one of the given
arrangements leaves two vertices with difference `d` free (`goF`); the last class may then have more
than `n / 2` vertices.
-/

namespace EcdCirculants

/-! ### Units and free vertices -/

/-- `AvoidsTwo` for `C_n(u L)` gives `AvoidsTwo` for `C_n(L)`. -/
lemma avoidsTwo_of_map {n u : ℕ} {L : List ℕ} (h : Six n L) (hu : Nat.Coprime u n)
    (hA : AvoidsTwo n (L.map fun j => nm n (u * j)).toFinset) : AvoidsTwo n L.toFinset := by
  classical
  have hn : 0 < n := by have := h.odd; lia
  have : NeZero n := ⟨hn.ne'⟩
  intro x y
  obtain ⟨S, hx, hy, ⟨F⟩⟩ := hA (u * x) (u * y)
  rw [List.toFinset_card_of_nodup (h.map hu).nodup, List.length_map,
    ← List.toFinset_card_of_nodup h.nodup] at F
  obtain ⟨S', -, hS, hF⟩ := F.exists_scale_mem (J' := L.toFinset) hu
    (fun j hj => h.bounds j (List.mem_toFinset.mp hj)) (fun k => by
      simp only [List.mem_toFinset, List.mem_map]; rfl)
  exact ⟨S', fun h => hx (hS x h), fun h => hy (hS y h), hF⟩

/-- `F` is a mask of vertices, and some colouring has a last class that misses all of them. -/
def FreeMask (n : ℕ) (J : Finset ℕ) (F : ℕ) : Prop :=
  ∃ S : Finset (ZMod n), (∀ x < n, F.testBit x = true → (x : ZMod n) ∉ S) ∧
    Nonempty (BlockColouring n J J.card S)

/-- The mask `F` contains two vertices with difference `d` or `-d`. -/
def freeDiff (n F d : ℕ) : Bool :=
  !Nat.beq (Nat.land F (Nat.lor (Nat.shiftRight F d) (Nat.shiftRight F (Nat.sub n d)))) 0

lemma freeDiff_spec {n F d : ℕ} (hF : F < 2 ^ n) (h : freeDiff n F d = true) (hd : d ≤ n) :
    ∃ x y, x < n ∧ y < n ∧ F.testBit x = true ∧ F.testBit y = true ∧
      ((y : ZMod n) - x = d ∨ (y : ZMod n) - x = -(d : ZMod n)) := by
  have hlt : ∀ x, F.testBit x = true → x < n := fun x hx => by
    by_contra hge
    rw [Nat.testBit_lt_two_pow (hF.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)))]
      at hx
    exact absurd hx (by simp)
  have h1 : F &&& (F >>> d ||| F >>> (n - d)) ≠ 0 := fun h0 => by
    unfold freeDiff at h
    have h0 : Nat.land F (Nat.lor (Nat.shiftRight F d) (Nat.shiftRight F (Nat.sub n d))) = 0 := h0
    rw [h0] at h
    exact absurd h (by simp)
  obtain ⟨x, hx⟩ := Nat.exists_testBit_of_ne_zero h1
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
    Bool.and_eq_true, Bool.or_eq_true] at hx
  obtain ⟨hx, hy | hy⟩ := hx
  · exact ⟨x, _, hlt _ hx, hlt _ hy, hx, hy, Or.inl (by push_cast; ring)⟩
  · refine ⟨x, _, hlt _ hx, hlt _ hy, hx, hy, Or.inr ?_⟩
    rw [Nat.cast_add, Nat.cast_sub hd, ZMod.natCast_self]; ring

/-- It is enough to have a free pair for every difference up to `n / 2`. -/
lemma avoidsTwo_of_freeDiff {n : ℕ} [NeZero n] {J : Finset ℕ}
    (h : ∀ d ≤ n / 2, ∃ F, F < 2 ^ n ∧ FreeMask n J F ∧ freeDiff n F d = true) :
    AvoidsTwo n J := by
  intro x y
  have key : ∃ d ≤ n / 2, y - x = (d : ZMod n) ∨ y - x = -(d : ZMod n) := by
    have hlt := ZMod.val_lt (y - x)
    by_cases h2 : (y - x).val ≤ n / 2
    · exact ⟨_, h2, Or.inl (ZMod.natCast_zmod_val _).symm⟩
    · refine ⟨n - (y - x).val, by lia, Or.inr ?_⟩
      rw [Nat.cast_sub hlt.le, ZMod.natCast_self, ZMod.natCast_zmod_val]; ring
  obtain ⟨d, hd, hxy⟩ := key
  obtain ⟨F, hF, ⟨S, hS, ⟨G⟩⟩, hf⟩ := h d hd
  obtain ⟨u, v, hu, hv, fu, fv, huv⟩ := freeDiff_spec hF hf (hd.trans (Nat.div_le_self _ _))
  have su := hS u hu fu
  have sv := hS v hv fv
  have move : ∀ {s z w : ZMod n}, z - s = w → w ∉ S → z ∉ S.map (Equiv.addRight s).toEmbedding := by
    intro s z w hz hw hm
    obtain ⟨w', hw', e⟩ := Finset.mem_map.mp hm
    have e : w' + s = z := e
    exact hw (by rwa [← hz, show z - s = w' by linear_combination -e])
  have : (v : ZMod n) - u = y - x ∨ (u : ZMod n) - v = y - x := by
    rcases hxy with h1 | h1 <;> rcases huv with h2 | h2
    · exact Or.inl (h2.trans h1.symm)
    · exact Or.inr (by linear_combination -h2 - h1)
    · exact Or.inr (by linear_combination -h2 - h1)
    · exact Or.inl (h2.trans h1.symm)
  rcases this with h1 | h1
  · exact ⟨_, move (s := x - u) (by ring) su, move (s := x - u) (by linear_combination -h1) sv,
      ⟨G.translate _⟩⟩
  · exact ⟨_, move (s := x - v) (by ring) sv, move (s := x - v) (by linear_combination -h1) su,
      ⟨G.translate _⟩⟩

/-! ### Three pairs, placed directly -/

/-- The free vertices after first fit for the pairs `a, b` and `c, d` and `e, f`. -/
def pack3Free (n a b c d e f : ℕ) : Option ℕ :=
  ev a fun a => ev b fun b => ev c fun c => ev d fun d => ev e fun e => ev f fun f =>
  ev (Nat.gcd (Nat.gcd n a) b) fun h => ev (Nat.gcd (Nat.gcd n c) d) fun h' =>
    ev (Nat.gcd (Nat.gcd n e) f) fun h'' =>
      match placeAll n 1 255 h a b (n / h) h 0 0 with
      | none => none
      | some st =>
        match placeAll n 1 255 h' c d (n / h') h' st.1 st.2 with
        | none => none
        | some st =>
          match placeAll n 1 255 h'' e f (n / h'') h'' st.1 st.2 with
          | none => none
          | some st => ev (Nat.sub (Nat.shiftLeft 1 n) 1) fun M =>
              some (Nat.land M (Nat.xor M st.1))

/-- `pack3Free` for a list of six jumps, if every pair generates a subgroup of order at least 7. -/
def full3Free (n : ℕ) : List ℕ → Option ℕ
  | [a, b, c, d, e, f] =>
    cond (Nat.ble 7 (n / Nat.gcd (Nat.gcd n a) b) && (Nat.ble 7 (n / Nat.gcd (Nat.gcd n c) d) &&
      Nat.ble 7 (n / Nat.gcd (Nat.gcd n e) f))) (pack3Free n a b c d e f) none
  | _ => none

lemma pack3Free_spec {n a b c d e f F : ℕ} (hs : Six n [a, b, c, d, e, f])
    (h1 : 7 ≤ n / Nat.gcd (Nat.gcd n a) b) (h2 : 7 ≤ n / Nat.gcd (Nat.gcd n c) d)
    (h3 : 7 ≤ n / Nat.gcd (Nat.gcd n e) f) (h : pack3Free n a b c d e f = some F) :
    F < 2 ^ n ∧ FreeMask n [a, b, c, d, e, f].toFinset F := by
  classical
  have hno := hs.odd
  have : NeZero n := ⟨by lia⟩
  obtain ⟨hab, hcd, hef, hd1, hd2⟩ := six_disjoint hs.nodup
  have pa := hs.bounds a (by simp)
  have pb := hs.bounds b (by simp)
  have pc := hs.bounds c (by simp)
  have pd := hs.bounds d (by simp)
  have pe := hs.bounds e (by simp)
  have pf := hs.bounds f (by simp)
  unfold pack3Free at h
  simp only [ev_eq] at h
  split at h
  · exact absurd h (by simp)
  next st₁ hst₁ =>
  split at h
  · exact absurd h (by simp)
  next st₂ hst₂ =>
  split at h
  · exact absurd h (by simp)
  next st₃ hst₃ =>
  obtain ⟨t₁, Q₁, hQ₁, -, hA₁⟩ := placeAll_spec (by norm_num) (accounts_zero 1 255) hst₁
  obtain ⟨t₂, Q₂, hQ₂, hd₂, hA₂⟩ := placeAll_spec (by norm_num) hA₁ hst₂
  obtain ⟨t₃, Q₃, hQ₃, hd₃, hA₃⟩ := placeAll_spec (by norm_num) hA₂ hst₃
  rw [Finset.union_empty] at hd₂ hd₃ hA₃
  obtain ⟨A⟩ := exists_placed_pair hno hab pa.1 pa.2 pb.1 pb.2 h1 t₁ hQ₁
  obtain ⟨B⟩ := exists_placed_pair hno hcd pc.1 pc.2 pd.1 pd.2 h2 t₂ hQ₂
  obtain ⟨C⟩ := exists_placed_pair hno hef pe.1 pe.2 pf.1 pf.2 h3 t₃ hQ₃
  have key : ∀ {A B : Finset ℕ}, Disjoint A B →
      Disjoint (Finset.univ.filter fun w : ZMod n => w.val ∈ A)
        (Finset.univ.filter fun w : ZMod n => w.val ∈ B) := fun hAB =>
    Finset.disjoint_filter.mpr fun w _ hw hw' => Finset.disjoint_left.mp hAB hw hw'
  have G := C.union (A.union B hd1 (key hd₂.symm)) hd2 (Finset.disjoint_union_right.mpr
    ⟨key (hd₃.mono_right Finset.subset_union_right),
      key (hd₃.mono_right Finset.subset_union_left)⟩)
  have hcard : [a, b, c, d, e, f].toFinset.card = 2 + (2 + 2) :=
    List.toFinset_card_of_nodup hs.nodup
  rw [← six_union, ← hcard] at G
  obtain rfl := Option.some.inj h
  have hM : Nat.sub (Nat.shiftLeft 1 n) 1 = 2 ^ n - 1 := by
    change 1 <<< n - 1 = _
    rw [Nat.one_shiftLeft]
  rw [hM]
  have h2n : 2 ^ n - 1 < 2 ^ n := Nat.sub_lt (by positivity) (by norm_num)
  refine ⟨lt_of_le_of_lt Nat.and_le_left h2n, _, fun x hx hb hxS => ?_, ⟨G⟩⟩
  have hb : ((2 ^ n - 1) &&& ((2 ^ n - 1) ^^^ st₃.1)).testBit x = true := hb
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one] at hb
  have hbit : st₃.1.testBit x = false := by simpa [hx] using hb
  have hv : ((x : ℕ) : ZMod n).val = x := ZMod.val_cast_of_lt hx
  have hin : x ∈ Q₃ ∪ (Q₂ ∪ Q₁) := by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hv] at hxS ⊢
    tauto
  rw [hA₃.1 x hin] at hbit
  exact absurd hbit (by simp)

lemma full3Free_spec {n F : ℕ} {L : List ℕ} (hs : Six n L) (h : full3Free n L = some F) :
    F < 2 ^ n ∧ FreeMask n L.toFinset F := by
  unfold full3Free at h
  split at h
  · next a b c d e f =>
    cases hb : (Nat.ble 7 (n / Nat.gcd (Nat.gcd n a) b) &&
      (Nat.ble 7 (n / Nat.gcd (Nat.gcd n c) d) && Nat.ble 7 (n / Nat.gcd (Nat.gcd n e) f))) with
    | false => rw [hb] at h; exact absurd h (by simp)
    | true =>
      rw [hb] at h
      simp only [Bool.and_eq_true, Nat.ble_eq] at hb
      exact pack3Free_spec hs hb.1 hb.2.1 hb.2.2 h
  · exact absurd h (by simp)

attribute [irreducible] pack3Free

/-- For every `d < k` one of the masks `Fs` has a free pair with difference `d`. -/
def coverD (n : ℕ) (Fs : List ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => Fs.any (fun F => freeDiff n F k) && coverD n Fs k

/-- First fit for the jumps `L` in the arrangements `ps`; the masks of the free vertices are collected
in `Fs`, and all differences must occur. -/
def goF (n : ℕ) (L : List ℕ) : List (List ℕ) → List ℕ → Bool
  | [], Fs => coverD n Fs (n / 2 + 1)
  | p :: ps, Fs =>
    match full3Free n (arr p L) with
    | none => goF n L ps Fs
    | some F => ev F fun F => goF n L ps (F :: Fs)

lemma coverD_spec {n : ℕ} {Fs : List ℕ} : ∀ {k : ℕ}, coverD n Fs k = true →
    ∀ d < k, ∃ F ∈ Fs, freeDiff n F d = true
  | 0, _, d, hd => absurd hd (Nat.not_lt_zero _)
  | k + 1, h, d, hd => by
    rw [coverD, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hd | rfl
    · exact coverD_spec h.2 d hd
    · exact List.any_eq_true.mp h.1

lemma avoidsTwo_of_goF {n : ℕ} {L : List ℕ} (hs : Six n L) (hL : L.length = 6) :
    ∀ {ps : List (List ℕ)} {Fs : List ℕ},
      (∀ p ∈ ps, p.isPerm [0, 1, 2, 3, 4, 5] = true) →
      (∀ F ∈ Fs, F < 2 ^ n ∧ FreeMask n L.toFinset F) → goF n L ps Fs = true →
        AvoidsTwo n L.toFinset
  | [], Fs, _, hF, h => by
    have : NeZero n := ⟨by have := hs.odd; lia⟩
    refine avoidsTwo_of_freeDiff fun d hd => ?_
    obtain ⟨F, hm, hf⟩ := coverD_spec h d (Nat.lt_succ_of_le hd)
    exact ⟨F, (hF F hm).1, (hF F hm).2, hf⟩
  | p :: ps, Fs, hp, hF, h => by
    have hps := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    rw [goF] at h
    split at h
    · exact avoidsTwo_of_goF hs hL hps hF h
    · next F hf =>
      rw [ev_eq] at h
      refine avoidsTwo_of_goF hs hL hps (fun F' hF' => ?_) h
      rcases List.mem_cons.mp hF' with rfl | hF'
      · have hperm := arr_perm (hp p (by simp)) hL
        rw [← toFinset_perm hperm]
        exact full3Free_spec (hs.perm hperm) hf
      · exact hF F' hF'

/-- `goF` succeeds for all jumps of the given orders; the first jump is a divisor of `n`. -/
def classF (n : ℕ) : List ℕ → List (List ℕ) → Bool
  | [o₁, o₂, o₃, o₄, o₅, o₆], ps =>
    (ps.all fun p => p.isPerm [0, 1, 2, 3, 4, 5]) && ev (n / o₁) fun a =>
    (jl n o₂).all fun b => ev b fun b => b == a ||
      (jl n o₃).all fun c => ev c fun c => c == a || c == b ||
        (jl n o₄).all fun d => ev d fun d => d == a || d == b || d == c ||
          (jl n o₅).all fun e => ev e fun e => e == a || e == b || e == c || e == d ||
            (jl n o₆).all fun f => ev f fun f => f == a || f == b || f == c || f == d ||
              f == e || goF n [a, b, c, d, e, f] ps []
  | _, _ => false

/-- All sets of six jumps whose orders pass `classF`. -/
theorem avoidsTwo_of_classF {n a b c d e f : ℕ} {ps : List (List ℕ)}
    (h : Six n [a, b, c, d, e, f]) (hK : classF n ([a, b, c, d, e, f].map (ord n)) ps = true) :
    AvoidsTwo n [a, b, c, d, e, f].toFinset := by
  have hn : 0 < n := by have := h.odd; lia
  have ha := h.bounds a (by simp)
  obtain ⟨u, hu, hua⟩ := exists_unit_normal h.odd ha.1 ha.2
  refine avoidsTwo_of_map h hu ?_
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
  simp only [classF, ev_eq, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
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
  exact avoidsTwo_of_goF h' rfl hps (by simp) k

/-! ### Classes with a small last class -/

/-- At most `4 g` vertices lie on `g` 4-cycles. -/
lemma card_squares_le (n g a b : ℕ) (t : ℕ → ℕ) :
    ((Finset.range g).biUnion fun u => sqAt n (u + g * t u) a b).card ≤ g * 4 := by
  have := Finset.card_biUnion_le_card_mul (Finset.range g)
    (fun u => sqAt n (u + g * t u) a b) 4 fun _ _ => Finset.card_le_four
  simpa using this

/-- `packOK` for a list of six jumps, with the property `AvoidsTwo`. -/
lemma avoidsTwo_of_pack_list {n a b c d e f m : ℕ} (h : Six n [a, b, c, d, e, f])
    (h1 : 7 ≤ Nat.lcm (ord n a) (ord n b)) (h2 : 7 ≤ Nat.lcm (ord n c) (ord n d))
    (h3 : 7 ≤ m) (hm : Nat.lcm (ord n e) (ord n f) = m) (hp : packOK n (n / m) m a b c d = true)
    (hs : 8 * (n / Nat.lcm (ord n a) (ord n b) + n / Nat.lcm (ord n c) (ord n d) + n / m) < n) :
    AvoidsTwo n [a, b, c, d, e, f].toFinset := by
  classical
  have hno := h.odd
  have hn : 0 < n := by lia
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨hab, hcd, hef, hd1, hd2⟩ := six_disjoint h.nodup
  have idx : ∀ x y, n / Nat.lcm (ord n x) (ord n y) = Nat.gcd (Nat.gcd n x) y := fun x y => by
    simp only [ord, ← pair_order hn]
    exact Nat.div_div_self ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)) hn.ne'
  rw [idx, idx, ← hm, idx] at hs
  rw [← hm, idx] at hp
  rw [← hm] at h3
  simp only [ord, ← pair_order hn] at h1 h2 h3 hp
  have pa := h.bounds a (by simp)
  have pb := h.bounds b (by simp)
  have pc := h.bounds c (by simp)
  have pd := h.bounds d (by simp)
  have pe := h.bounds e (by simp)
  have pf := h.bounds f (by simp)
  obtain ⟨t, t', Q, Q', hQ, hQ', hdQ, hcnt⟩ := exists_pack (by lia) hp
  let P : (ℕ → ℕ) → ℕ → ℕ → Finset ℕ := fun t a b =>
    (Finset.range (Nat.gcd (Nat.gcd n a) b)).biUnion fun u =>
      sqAt n (u + Nat.gcd (Nat.gcd n a) b * t u) a b
  have hin : ∀ t a b, ∀ u < Nat.gcd (Nat.gcd n a) b,
      ∀ x ∈ sqAt n (u + Nat.gcd (Nat.gcd n a) b * t u) a b, x ∈ P t a b := fun t a b u hu x hx =>
    Finset.mem_biUnion.mpr ⟨u, Finset.mem_range.mpr hu, hx⟩
  have hsub : ∀ {t a b} {Q : Finset ℕ}, (∀ u < Nat.gcd (Nat.gcd n a) b,
      ∀ x ∈ sqAt n (u + Nat.gcd (Nat.gcd n a) b * t u) a b, x ∈ Q) → P t a b ⊆ Q := by
    intro t a b Q hQ x hx
    obtain ⟨u, hu, hx⟩ := Finset.mem_biUnion.mp hx
    exact hQ u (Finset.mem_range.mp hu) x hx
  have s1 := hsub hQ
  have s2 := hsub hQ'
  obtain ⟨F⟩ := exists_placed_pair hno hab pa.1 pa.2 pb.1 pb.2 h1 t (hin t a b)
  obtain ⟨G⟩ := exists_placed_pair hno hcd pc.1 pc.2 pd.1 pd.2 h2 t' (hin t' c d)
  obtain ⟨m', e₁, f₁, hnm, hm7, he, hf, ⟨H⟩⟩ :=
    exists_component_square hno hef pe.1 pe.2 pf.1 pf.2 h3
  have hq0 : 0 < Nat.gcd (Nat.gcd n e) f := Nat.gcd_pos_of_pos_right _ pf.1
  have hmm : n / Nat.gcd (Nat.gcd n e) f = m' := by
    generalize Nat.gcd (Nat.gcd n e) f = q at *
    rw [hnm]; exact Nat.mul_div_cancel_left _ hq0
  rw [hmm] at hcnt
  generalize Nat.gcd (Nat.gcd n e) f = q at *
  have : NeZero m' := ⟨by lia⟩
  let A : Finset (ZMod n) := (Finset.univ.filter fun w : ZMod n => w.val ∈ P t a b) ∪
    Finset.univ.filter fun w : ZMod n => w.val ∈ P t' c d
  have FG : BlockColouring n ({a, b} ∪ {c, d}) (2 + 2) A :=
    F.union G hd1 (Finset.disjoint_filter.mpr fun w _ hw hw' =>
      Finset.disjoint_left.mp hdQ (s1 hw) (s2 hw'))
  let S : Finset (ZMod m') := {0, (e₁ : ZMod m'), (e₁ : ZMod m') + f₁, (f₁ : ZMod m')}
  have hS : S.card ≤ 4 := Finset.card_le_four
  let T : ℕ → Finset (ZMod m') := fun r =>
    (A.filter fun w => w.val % q = r).image fun w => ((w.val / q : ℕ) : ZMod m')
  have hT : ∀ r, (T r).card * S.card < m' := fun r => by
    refine lt_of_le_of_lt (Nat.mul_le_mul (Finset.card_image_le.trans ?_) hS) (hcnt r)
    refine Finset.card_le_card_of_injOn ZMod.val (fun w hw => ?_)
      fun x _ y _ hxy => ZMod.val_injective n hxy
    obtain ⟨hw, hr⟩ := Finset.mem_filter.mp hw
    refine Finset.mem_filter.mpr ⟨?_, hr⟩
    rcases Finset.mem_union.mp hw with hw | hw
    · exact Finset.mem_union_left _ (s1 (Finset.mem_filter.mp hw).2)
    · exact Finset.mem_union_right _ (s2 (Finset.mem_filter.mp hw).2)
  choose s hsT using fun r => exists_translate_avoid (T r) S (hT r)
  obtain ⟨H'⟩ := H.exists_placed hnm s
  have himg : ({e₁, f₁} : Finset ℕ).image (q * ·) = {e, f} := by
    rw [Finset.image_insert, Finset.image_singleton, ← he, ← hf]
  rw [himg] at H'
  have R := H'.union FG hd2 (by
    rw [Finset.disjoint_left]
    intro w hw hwA
    have hw := (Finset.mem_filter.mp hw).2
    refine hsT (w.val % q) _ hw ?_
    rw [sub_add_cancel]
    exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hwA, rfl⟩, rfl⟩)
  have hcard : [a, b, c, d, e, f].toFinset.card = 2 + (2 + 2) :=
    List.toFinset_card_of_nodup h.nodup
  rw [← six_union, ← hcard] at R
  refine avoidsTwo_of_card R ?_
  have hc : ∀ Q : Finset ℕ, (Finset.univ.filter fun w : ZMod n => w.val ∈ Q).card ≤ Q.card :=
    fun Q => Finset.card_le_card_of_injOn ZMod.val (fun w hw => (Finset.mem_filter.mp hw).2)
      fun x _ y _ hxy => ZMod.val_injective n hxy
  have c1 := (hc _).trans (card_squares_le n (Nat.gcd (Nat.gcd n a) b) a b t)
  have c2 := (hc _).trans (card_squares_le n (Nat.gcd (Nat.gcd n c) d) c d t')
  have c3 : A.card ≤ _ := Finset.card_union_le _ _
  have c4 := (card_placed_le hnm S s).trans (Nat.mul_le_mul_left q hS)
  refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Finset.card_union_le _ _)) ?_
  have c5 := c3.trans (Nat.add_le_add c1 c2)
  have c6 := Nat.add_le_add c4 c5
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 c6) (by lia)

/-- The last class for the class `K` has fewer than `n / 2` vertices. -/
def smallK (n : ℕ) (K : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  Nat.blt (8 * (n / Nat.lcm K.1 K.2.1 + n / Nat.lcm K.2.2.1 K.2.2.2.1 + n / K.2.2.2.2)) n

/-- All sets of six jumps whose orders belong to a class that passes `classOK` and `smallK`. -/
theorem avoidsTwo_of_class {n a b c d e f : ℕ} (h : Six n [a, b, c, d, e, f])
    (hK : classOK n (ord n a, ord n b, ord n c, ord n d, Nat.lcm (ord n e) (ord n f)) = true)
    (hs : smallK n (ord n a, ord n b, ord n c, ord n d, Nat.lcm (ord n e) (ord n f)) = true) :
    AvoidsTwo n [a, b, c, d, e, f].toFinset := by
  have hn : 0 < n := by have := h.odd; lia
  have ha := h.bounds a (by simp)
  obtain ⟨u, hu, hua⟩ := exists_unit_normal h.odd ha.1 ha.2
  refine avoidsTwo_of_map h hu ?_
  have h' := h.map hu
  have oa := h.ord_map hu (j := a) (by simp)
  have ob := h.ord_map hu (j := b) (by simp)
  have oc := h.ord_map hu (j := c) (by simp)
  have od := h.ord_map hu (j := d) (by simp)
  have oe := h.ord_map hu (j := e) (by simp)
  have of := h.ord_map hu (j := f) (by simp)
  rw [← oa] at hua
  rw [← oa, ← ob, ← oc, ← od, ← oe, ← of] at hK hs
  simp only [List.map_cons, List.map_nil] at h' ⊢
  generalize nm n (u * a) = a at *
  generalize nm n (u * b) = b at *
  generalize nm n (u * c) = c at *
  generalize nm n (u * d) = d at *
  generalize nm n (u * e) = e at *
  generalize nm n (u * f) = f at *
  have mb := mem_jl hn (h'.bounds b (by simp)).2 rfl
  have mc := mem_jl hn (h'.bounds c (by simp)).2 rfl
  have md := mem_jl hn (h'.bounds d (by simp)).2 rfl
  have hs := Nat.blt_eq.mp hs
  have hnd := h'.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3⟩, ⟨d1, d2⟩, e1⟩ := hnd
  simp only [classOK, ev_eq, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, Nat.blt_eq, ← hua] at hK
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k⟩ := hK
  have k := (k b mb).resolve_left (Ne.symm a1)
  by_cases hs' : ord n c = ord n d ∧ d < c
  · have md' : d ∈ jl n (ord n c) := hs'.1 ▸ md
    have mc' : c ∈ jl n (ord n d) := hs'.1 ▸ mc
    have k := (k d md').resolve_left (by rintro (h | h); exacts [a3 h.symm, b2 h.symm])
    have k := (k c mc').resolve_left (by
      rintro (((h | h) | h) | ⟨-, h⟩); exacts [a2 h.symm, b1 h.symm, c1 h, by lia])
    have hp : [a, b, d, c, e, f].Perm [a, b, c, d, e, f] :=
      ((List.Perm.swap c d [e, f]).cons b).cons a
    rw [← toFinset_perm hp]
    exact avoidsTwo_of_pack_list (h'.perm hp) k1 (by rw [Nat.lcm_comm]; exact k2) k3 rfl k
      (by rw [Nat.lcm_comm (ord n d)]; exact hs)
  · have k := (k c mc).resolve_left (by rintro (h | h); exacts [a2 h.symm, b1 h.symm])
    have k := (k d md).resolve_left (by
      rintro (((h | h) | h) | h); exacts [a3 h.symm, b2 h.symm, c1 h.symm, hs' h])
    exact avoidsTwo_of_pack_list h' k1 k2 k3 rfl k hs

end EcdCirculants
