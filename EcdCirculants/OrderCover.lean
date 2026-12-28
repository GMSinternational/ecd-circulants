import EcdCirculants.OrderRule
import EcdCirculants.TwelveCover

/-!
# Checking all orders of `2 r` jumps for a given `n`

`sweepOK n r D X` goes through all lists of `2 r` divisors of `n` in decreasing order and checks that
one of the arrangements in `X` satisfies `fitOK`.  Lists with `r` orders of at least `32 r` are
skipped, since the property `AvoidsTwo` is clear for them (`avoidsTwo_of_large_half`).  If the check
succeeds and the property is known for fewer jumps, it holds for all connected `C_n(J)` with `2 r` jumps
(`avoidsTwo_of_sweepOK`).
-/

namespace EcdCirculants

/-! ### The check, in a form that the kernel evaluates quickly -/

/-- Entry `i` of a list, or 0. -/
def nth : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, i + 1 => nth l i

/-- The lcm of the entries `x` of `t`. -/
def lcmAt (t : List ℕ) : List ℕ → ℕ
  | [] => 1
  | i :: x => ev (lcmAt t x) fun m => ev (nth t i) fun a => Nat.div (Nat.mul a m) (Nat.gcd a m)

/-- `fitPairs` for the entries `x` of `t`. -/
def fitGo (n q : ℕ) (t : List ℕ) : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, W => Nat.blt (Nat.mul 8 W) q
  | p + 1, i :: j :: x, E, W =>
    ev (nth t i) fun a => ev (nth t j) fun b => ev (Nat.div (Nat.mul a b) (Nat.gcd a b)) fun K =>
      ev (Nat.div n K) fun h => ev (Nat.gcd h q) fun g => ev (Nat.div h g) fun c =>
        Nat.ble 7 K && (Nat.blt (Nat.mul 16 (Nat.add (Nat.add (Nat.mul E (Nat.sub g 1)) W)
          (Nat.mul (Nat.sub c 1) (Nat.sub (Nat.mul 2 g) 1)))) q &&
            ev (Nat.add E c) fun E => ev (Nat.add W h) fun W => fitGo n q t p x E W)
  | _ + 1, _, _, _ => false

/-- `fitOK` for the arrangement `x` of `t`. -/
def fitAt (n p : ℕ) (x t : List ℕ) : Bool :=
  ev (lcmAt t (x.drop (Nat.mul 2 p))) fun m => !Nat.beq m 5 && ev (Nat.div n m) fun q =>
    fitGo n q t p x 0 0

lemma nth_eq : ∀ (l : List ℕ) (i : ℕ), nth l i = l.getD i 0
  | [], _ => by simp [nth]
  | a :: _, 0 => rfl
  | _ :: l, i + 1 => by rw [nth, nth_eq l i, List.getD_cons_succ]

lemma lcmAt_eq (t : List ℕ) : ∀ x : List ℕ, lcmAt t x = (arr x t).foldr Nat.lcm 1
  | [] => rfl
  | i :: x => by
    simp only [lcmAt, ev_eq, lcmAt_eq t x, nth_eq]
    rfl

lemma fitGo_eq (n q : ℕ) (t : List ℕ) : ∀ (p : ℕ) (x : List ℕ) (E W : ℕ),
    fitGo n q t p x E W = fitPairs n q p (arr x t) E W
  | 0, _, _, _ => rfl
  | p + 1, [], _, _ => rfl
  | p + 1, [_], _, _ => rfl
  | p + 1, i :: j :: x, E, W => by
    simp only [fitGo, ev_eq, nth_eq, fitGo_eq n q t p x]
    simp only [arr, List.map_cons, fitPairs, ev_eq]
    rfl

lemma fitAt_eq (n p : ℕ) (x t : List ℕ) : fitAt n p x t = fitOK n p (arr x t) := by
  have h : arr (x.drop (2 * p)) t = (arr x t).drop (2 * p) := by simp only [arr, List.map_drop]
  have h' : lcmAt t (x.drop (Nat.mul 2 p)) = ((arr x t).drop (2 * p)).foldr Nat.lcm 1 := by
    rw [← h]; exact lcmAt_eq t _
  simp only [fitAt, fitOK, ev_eq, h', fitGo_eq]
  rfl

/-- `f` for all lists `u.reverse ++ acc` and their lcm, `u` a nondecreasing list of `k` elements of `D`
from `prev` on, except those where the last `r` elements of `u` are at least `T`; `m` is the lcm of
`acc`. -/
def sweep (D : List ℕ) (r T : ℕ) (f : ℕ → List ℕ → Bool) : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, m, acc => f m acc
  | k + 1, prev, m, acc => D.all fun d => Nat.blt d prev ||
      ((Nat.beq (k + 1) r && Nat.ble T d) ||
        ev (Nat.div (Nat.mul d m) (Nat.gcd d m)) fun m => sweep D r T f k d m (d :: acc))

/-- There is one jump of order 3, and there are at most 2, 3, 3 jumps of order 5, 7, 9. -/
def tooMany (t : List ℕ) : Bool :=
  Nat.blt 1 (t.count 3) || (Nat.blt 2 (t.count 5) || (Nat.blt 3 (t.count 7) || Nat.blt 3 (t.count 9)))

/-- The orders `t` with lcm `m` do not generate the group, or there are not so many jumps of a small
order, or some arrangement satisfies `fitOK`. -/
def fitSome (n : ℕ) (X : List (ℕ × List ℕ)) (m : ℕ) (t : List ℕ) : Bool :=
  !Nat.beq m n || (tooMany t || ((X.any fun x => fitAt n x.1 x.2 t) ||
    t.any fun o => Nat.blt o 32 && Nat.blt (jl n o).length (t.count o)))

/-- `D` contains the divisors `d ≥ 3` of `n` with `64 b ≤ d < 64 b + k`. -/
def divRow (n : ℕ) (D : List ℕ) (b k : ℕ) : Bool :=
  Nat.rec true (fun j ih => Bool.rec ih
    (Bool.rec false ih (Nat.ble (Nat.add (Nat.mul 64 b) j) 2 || D.elem (Nat.add (Nat.mul 64 b) j)))
      (Nat.beq (Nat.mod n (Nat.add (Nat.mul 64 b) j)) 0)) k

/-- `D` contains the divisors `d ≥ 3` of `n` with `d < 64 k`. The rows keep the recursion short. -/
def divOK (n : ℕ) (D : List ℕ) (k : ℕ) : Bool :=
  Nat.rec true (fun b ih => Bool.rec false ih (divRow n D b 64)) k

/-- The arrangements in `X` are permutations of `2 r` positions, with at least one and at most `r`
pairs. -/
def arrOK (r : ℕ) (X : List (ℕ × List ℕ)) : Bool :=
  X.all fun x => Nat.blt 0 x.1 && (Nat.ble x.1 r && x.2.isPerm (List.range (2 * r)))

/-- All checks for the order `n` and `2 r` jumps; `D` is the list of the divisors of `n` from 3 on. -/
def sweepOK (n r : ℕ) (D : List ℕ) (X : List (ℕ × List ℕ)) : Bool :=
  divOK n D (Nat.div n 64 + 1) && sweep D r (32 * r) (fitSome n X) (2 * r) 0 1 []

/-! ### Correctness -/

lemma sweep_spec {D : List ℕ} {r T : ℕ} {f : ℕ → List ℕ → Bool} : ∀ {k prev : ℕ} {acc : List ℕ},
    sweep D r T f k prev (acc.foldr Nat.lcm 1) acc = true → ∀ u : List ℕ, u.length = k →
      (∀ x ∈ u, x ∈ D) → u.Pairwise (· ≤ ·) → (∀ x ∈ u, prev ≤ x) →
        (0 < r ∧ r ≤ k ∧ T ≤ u.getD (k - r) 0) ∨
          f ((u.reverse ++ acc).foldr Nat.lcm 1) (u.reverse ++ acc) = true
  | 0, _, acc, h, u, hu, _, _, _ => by
    obtain rfl := List.length_eq_zero_iff.mp hu
    exact Or.inr h
  | k + 1, prev, acc, h, [], hu, _, _, _ => by simp at hu
  | k + 1, prev, acc, h, d :: u, hu, hD, hp, hge => by
    simp only [sweep, ev_eq, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq,
      Nat.ble_eq] at h
    have hu : u.length = k := by simpa using hu
    rw [List.pairwise_cons] at hp
    rcases (h d (hD d (by simp))).resolve_left (hge d (by simp)).not_gt with ⟨h1, h2⟩ | h1
    · have h1 : k + 1 = r := Nat.eq_of_beq_eq_true h1
      left
      refine ⟨by lia, by lia, ?_⟩
      rw [h1, Nat.sub_self]
      exact h2
    · have h1 : sweep D r T f k d ((d :: acc).foldr Nat.lcm 1) (d :: acc) = true := h1
      rcases sweep_spec h1 u hu (fun x hx => hD x (List.mem_cons_of_mem _ hx)) hp.2 hp.1 with
        ⟨h2, h3, h4⟩ | h2
      · left
        refine ⟨h2, by lia, ?_⟩
        rw [show k + 1 - r = k - r + 1 by lia, List.getD_cons_succ]
        exact h4
      · right
        rw [List.reverse_cons, List.append_assoc]
        exact h2

lemma mem_of_divRow {n b j : ℕ} {D : List ℕ} : ∀ {k : ℕ}, divRow n D b k = true → j < k →
    64 * b + j ∣ n → 3 ≤ 64 * b + j → 64 * b + j ∈ D
  | 0, _, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | k + 1, h, hj, hd, h3 => by
    have e : divRow n D b (k + 1) = Bool.rec (divRow n D b k) (Bool.rec false (divRow n D b k)
      (Nat.ble (64 * b + k) 2 || D.elem (64 * b + k))) (Nat.beq (Nat.mod n (64 * b + k)) 0) := rfl
    rw [e] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h5 | rfl
    · refine mem_of_divRow (k := k) ?_ h5 hd h3
      cases h1 : Nat.beq (Nat.mod n (64 * b + k)) 0 with
      | false => rw [h1] at h; exact h
      | true =>
        rw [h1] at h
        cases h2 : (Nat.ble (64 * b + k) 2 || D.elem (64 * b + k)) with
        | false => rw [h2] at h; exact absurd h (by simp)
        | true => rw [h2] at h; exact h
    · have h0 : Nat.mod n (64 * b + j) = 0 := Nat.mod_eq_zero_of_dvd hd
      have h1 : Nat.beq (Nat.mod n (64 * b + j)) 0 = true := by rw [h0]; rfl
      rw [h1] at h
      cases h2 : (Nat.ble (64 * b + j) 2 || D.elem (64 * b + j)) with
      | false => rw [h2] at h; exact absurd h (by simp)
      | true =>
        rw [Bool.or_eq_true, Nat.ble_eq] at h2
        rcases h2 with h2 | h2
        · lia
        · exact List.elem_iff.mp h2

lemma mem_of_divOK {n d : ℕ} {D : List ℕ} (hd : d ∣ n) (h3 : 3 ≤ d) : ∀ {k : ℕ},
    divOK n D k = true → d < 64 * k → d ∈ D
  | 0, _, h => by lia
  | k + 1, h, hk => by
    have e : divOK n D (k + 1) = Bool.rec false (divOK n D k) (divRow n D k 64) := rfl
    rw [e] at h
    cases h1 : divRow n D k 64 with
    | false => rw [h1] at h; exact absurd h (by simp)
    | true =>
      rw [h1] at h
      rcases Nat.lt_or_ge d (64 * k) with h2 | h2
      · exact mem_of_divOK hd h3 h h2
      · have e1 : 64 * k + (d - 64 * k) = d := by lia
        have := mem_of_divRow (j := d - 64 * k) h1 (by lia) (by rwa [e1]) (by rwa [e1])
        rwa [e1] at this

lemma not_tooMany {n : ℕ} {L : List ℕ} (h : Six n L) : tooMany (L.map (ord n)) = false := by
  have h3 := count_ord_le (o := 3) h
  have h5 := count_ord_le (o := 5) h
  have h7 := count_ord_le (o := 7) h
  have h9 := count_ord_le (o := 9) h
  have c : ∀ o, (jl n o).length = ((List.range (o / 2 + 1)).filter fun k => Nat.gcd k o == 1).length :=
    fun o => by unfold jl; rw [List.length_map]
  have c3 : (jl n 3).length = 1 := (c 3).trans (by decide +kernel)
  have c5 : (jl n 5).length = 2 := (c 5).trans (by decide +kernel)
  have c7 : (jl n 7).length = 3 := (c 7).trans (by decide +kernel)
  have c9 : (jl n 9).length = 3 := (c 9).trans (by decide +kernel)
  rw [Bool.eq_false_iff]
  intro ht
  simp only [tooMany, Bool.or_eq_true, Nat.blt_eq] at ht
  lia

lemma isPerm_length {p : List ℕ} {N : ℕ} (h : p.isPerm (List.range N) = true) : p.length = N := by
  rw [(List.isPerm_iff.mp h).length_eq, List.length_range]

lemma arr_range (l : List ℕ) : arr (List.range l.length) l = l := by
  refine List.ext_getElem (by simp [arr]) fun k h1 h2 => ?_
  simp [arr, List.getElem?_eq_getElem h2]

lemma arr_perm' {p l : List ℕ} (h : p.isPerm (List.range l.length) = true) : (arr p l).Perm l := by
  have h1 := (List.isPerm_iff.mp h).map fun i => l.getD i 0
  have h2 : (List.range l.length).map (fun i => l.getD i 0) = l := arr_range l
  rwa [h2] at h1

lemma arr_map' {p l : List ℕ} (g : ℕ → ℕ) (h : p.isPerm (List.range l.length) = true) :
    arr p (l.map g) = (arr p l).map g := by
  unfold arr
  rw [List.map_map]
  refine List.map_congr_left fun i hi => ?_
  have hi : i < l.length := List.mem_range.mp ((List.isPerm_iff.mp h).mem_iff.mp hi)
  simp [List.getElem?_eq_getElem hi]

/-- `r` of the `2 r` jumps have order at least `32 r`. -/
lemma avoidsTwo_of_large_half {n r : ℕ} {l : List ℕ} (hs : Six n l) (hl : l.length = 2 * r)
    (hr : 0 < r) (h : ∀ k < r, 32 * r ≤ ord n (l.getD k 0)) : AvoidsTwo n l.toFinset := by
  classical
  have hn : 0 < n := by have := hs.odd; lia
  let e : ℕ → ℕ := fun k => l.getD k 0
  have he : ∀ k (hk : k < l.length), e k = l[k] := fun k hk => List.getD_eq_getElem _ _ hk
  have hinj : ∀ k < l.length, ∀ k' < l.length, e k = e k' → k = k' := fun k hk k' hk' h => by
    rw [he k hk, he k' hk'] at h
    exact (hs.nodup.getElem_inj_iff).mp h
  have hall : (∅ : Finset ℕ).image (n * ·) ∪
      (Finset.range r).biUnion (fun i => ({e i, e (r + i)} : Finset ℕ)) = l.toFinset := by
    rw [Finset.image_empty, Finset.empty_union]
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi, rfl | rfl⟩
      · rw [he _ (by lia)]; exact List.mem_toFinset.mpr (List.getElem_mem _)
      · rw [he _ (by lia)]; exact List.mem_toFinset.mpr (List.getElem_mem _)
    · intro hx
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
      rw [← he k hk]
      rcases Nat.lt_or_ge k r with hkr | hkr
      · exact ⟨k, hkr, Or.inl rfl⟩
      · exact ⟨k - r, by lia, Or.inr (congrArg e (by lia))⟩
  have := avoidsTwo_of_large_pairs_over (n := n) (q := n) (m := 1) (p := r) (mul_one n).symm hr
    (avoidsTwo_empty 1) e (fun i => e (r + i))
    (fun i hi h => by have := hinj _ (by lia) _ (by lia) h; lia)
    (fun i hi j hj hij => by
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
      rcases hx with rfl | rfl <;> rcases hx' with h | h <;>
        · have := hinj _ (by lia) _ (by lia) h; lia)
    (by simp) (by rw [hall]; exact hs.good)
    (fun i hi => by
      have h1 := h i hi
      have h2 : Nat.gcd (Nat.gcd n (e i)) (e (r + i)) ≤ Nat.gcd n (e i) :=
        Nat.gcd_le_left _ (Nat.gcd_pos_of_pos_left _ hn)
      calc 32 * r * 1 * Nat.gcd (Nat.gcd n (e i)) (e (r + i))
          ≤ ord n (e i) * Nat.gcd n (e i) := Nat.mul_le_mul (by rw [mul_one]; exact h1) h2
        _ ≤ n := Nat.div_mul_le_self _ _)
  rwa [hall] at this

/-- **From a rule for the orders to all graphs of order `n`.** Let `f m t` be a test for the lists `t` of the
orders of `2 r` jumps in decreasing order, `m` their lcm, that implies the property `AvoidsTwo`. If `sweep`
succeeds for `f`, all connected `C_n(J)` with `2 r` jumps have the property. -/
theorem avoidsTwo_of_sweep {n r : ℕ} {D : List ℕ} {f : ℕ → List ℕ → Bool}
    (hf : ∀ l : List ℕ, Six n l → l.length = 2 * r → f n (l.map (ord n)) = true →
      AvoidsTwo n l.toFinset) (hD : divOK n D (Nat.div n 64 + 1) = true)
    (hsw : sweep D r (32 * r) f (2 * r) 0 1 [] = true) {J : Finset ℕ}
    (hJ : GoodJumps n J) (hcard : J.card = 2 * r) (hr : 0 < r)
    (hg : Nat.gcd n (J.gcd id) = 1) : AvoidsTwo n J := by
  classical
  have hn : 0 < n := hJ.odd.pos
  have hno : n % 2 = 1 := Nat.odd_iff.mp hJ.odd
  -- the jumps by decreasing order
  obtain ⟨γ, g1, g2, g3, g4⟩ := exists_antitone_enum J fun j => ord n j
  rw [hcard] at g1 g2 g3 g4
  set l := (List.range (2 * r)).map γ with hl
  have hlen : l.length = 2 * r := by simp [hl]
  have hlJ : l.toFinset = J := by
    ext x
    simp only [hl, List.mem_toFinset, List.mem_map, List.mem_range]
    exact ⟨fun ⟨k, hk, e⟩ => e ▸ g1 k hk, fun hx => g3 x hx⟩
  have hs : Six n l := by
    refine ⟨hno, ?_, fun j hj => ?_⟩
    · refine List.Nodup.map_on (fun x hx y hy hxy => ?_) List.nodup_range
      exact g2 x (List.mem_range.mp hx) y (List.mem_range.mp hy) hxy
    · have : j ∈ J := by rw [← hlJ]; exact List.mem_toFinset.mpr hj
      exact ⟨hJ.pos _ this, hJ.lt _ this⟩
  have hget : ∀ k < 2 * r, l.getD k 0 = γ k := fun k hk => by
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hk)]
    simp [hl]
  rw [← hlJ]
  set t := l.map (ord n) with ht
  have htl : t.length = 2 * r := by rw [ht, List.length_map, hlen]
  have hpw : t.reverse.Pairwise (· ≤ ·) := by
    rw [List.pairwise_reverse, ht, hl, List.map_map, List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) List.pairwise_lt_range
    exact g4 b (List.mem_range.mp hb) a (le_of_lt hab)
  have hmem : ∀ x ∈ t.reverse, x ∈ D := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
    have h1 := ord_mem_divs hno (hs.bounds j hj).1 (hs.bounds j hj).2
    simp only [divs, List.mem_filter, List.mem_range, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at h1
    have h2 : n / 64 = Nat.div n 64 := rfl
    exact mem_of_divOK (Nat.dvd_of_mod_eq_zero h1.2.2) h1.2.1 hD (by lia)
  rcases sweep_spec (acc := []) hsw t.reverse (by rw [List.length_reverse, htl]) hmem hpw
    (fun _ _ => Nat.zero_le _) with ⟨-, -, h1⟩ | h1
  · -- `r` large orders
    refine avoidsTwo_of_large_half hs hlen hr fun k hk => ?_
    rw [List.getD_eq_getElem _ _ (by rw [List.length_reverse, htl]; lia), List.getElem_reverse] at h1
    have h2 : t[t.length - 1 - (2 * r - r)]'(by lia) = ord n (γ (r - 1)) := by
      simp only [ht, hl, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
      congr 2; lia
    rw [h2] at h1
    rw [hget k (by lia)]
    exact h1.trans (g4 (r - 1) (by lia) k (by lia))
  · rw [List.reverse_reverse, List.append_nil] at h1
    have h2 : t.foldr Nat.lcm 1 = n := by
      rw [ht, ← genOrder_toFinset hn, hlJ, genOrder, hg, Nat.div_one]
    rw [h2] at h1
    exact hf l hs hlen h1

/-- `fitSome` implies the property `AvoidsTwo`, if it is known for fewer jumps. -/
lemma avoidsTwo_of_fitSome {n r : ℕ} {X : List (ℕ × List ℕ)}
    (IH : ∀ s, 0 < s → s < r → StrongFor s) (hX : arrOK r X = true) {l : List ℕ} (hs : Six n l)
    (hlen : l.length = 2 * r) (h : fitSome n X n (l.map (ord n)) = true) :
    AvoidsTwo n l.toFinset := by
  simp only [arrOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq, Nat.ble_eq] at hX
  simp only [fitSome, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, Bool.and_eq_true,
    Nat.blt_eq] at h
  rcases h with h | h | ⟨x, hx, h⟩ | ⟨o, -, -, h⟩
  · exact absurd h (by simp)
  · rw [not_tooMany hs] at h
    exact absurd h (by simp)
  · obtain ⟨x1, x2, x3⟩ := hX x hx
    rw [← hlen] at x3
    have hperm := arr_perm' x3
    rw [fitAt_eq, arr_map' _ x3] at h
    rw [← toFinset_perm hperm]
    exact avoidsTwo_of_fitOK (hs.perm hperm) (hperm.length_eq.trans hlen) x1 x2 IH h
  · exact absurd (count_ord_le hs) h.not_ge

/-- **From the check to all graphs of order `n`.** Let the property `AvoidsTwo` be known for `2 s < 2 r`
jumps, and let `X` be a list of arrangements. If `sweepOK n r D X` succeeds, all connected `C_n(J)` with `2 r` jumps have the property.

**検査から、位数 `n` のすべてのグラフへ。** ジャンプの数が `2 s < 2 r` の場合に、性質 `AvoidsTwo` が
分かっているとする。`sweepOK n r D X` が成功すれば、`2 r` 個のジャンプを持つ連結な `C_n(J)` は、すべて
この性質を持つ。 -/
theorem avoidsTwo_of_sweepOK {n r : ℕ} {D : List ℕ} {X : List (ℕ × List ℕ)}
    (IH : ∀ s, 0 < s → s < r → StrongFor s) (hX : arrOK r X = true) (h : sweepOK n r D X = true)
    {J : Finset ℕ}
    (hJ : GoodJumps n J) (hcard : J.card = 2 * r) (hr : 0 < r)
    (hg : Nat.gcd n (J.gcd id) = 1) : AvoidsTwo n J := by
  rw [sweepOK, Bool.and_eq_true] at h
  exact avoidsTwo_of_sweep (fun l hs hl hf => avoidsTwo_of_fitSome IH hX hs hl hf) h.1 h.2 hJ hcard hr hg

end EcdCirculants
