import EcdCirculants.Theorem19

/-!
# Theorem 19 with two straight vertices (draft)

Positions along the `a`-cycle are cut at `0` and `s`; along the `b`-cycle at `0` and `t`.
Each path is coloured alternately from a start bit, except that the colour does not change at a
straight vertex (`a`-positions `p, q`, `b`-positions `p', q'`).
-/

namespace EcdCirculants

/-- Number of the straight positions `p, q` in `[lo, i]`. -/
def cnt2 (p q lo i : ℕ) : ℕ := (if lo ≤ p ∧ p ≤ i then 1 else 0) + (if lo ≤ q ∧ q ≤ i then 1 else 0)

/-- Class of the edge at position `i` on a cycle cut at `0` and `s`, with start bits `x1, x2`
and straight positions `p, q`. -/
def clsS (s p q x1 x2 i : ℕ) : Fin 3 :=
  if i = 0 ∨ i = s then 2
  else if i < s then ⟨(x1 + (i - 1) + cnt2 p q 2 i) % 2, by lia⟩
  else ⟨(x2 + (i - s - 1) + cnt2 p q (s + 2) i) % 2, by lia⟩

/-- At a position that is neither a cut end nor straight, the two edges alternate. -/
lemma clsS_generic {s p q x1 x2 i : ℕ} (h0 : i ≠ 0) (h1 : i ≠ 1) (hs : i ≠ s) (hs1 : i ≠ s + 1)
    (hp : i ≠ p) (hq : i ≠ q) :
    clsS s p q x1 x2 i ≠ 2 ∧ clsS s p q x1 x2 (i - 1) ≠ 2 ∧
      clsS s p q x1 x2 i ≠ clsS s p q x1 x2 (i - 1) := by
  simp only [clsS, cnt2, ne_eq]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> simp only [Fin.ext_iff, Fin.val_two] <;> lia

/-- At a straight position (interior of a path), the two edges have the same class. -/
lemma clsS_straight {s p q x1 x2 i : ℕ} (h0 : i ≠ 0) (h1 : i ≠ 1) (hs : i ≠ s) (hs1 : i ≠ s + 1)
    (hpq : p ≠ q) (hp : i = p) :
    clsS s p q x1 x2 i ≠ 2 ∧ clsS s p q x1 x2 i = clsS s p q x1 x2 (i - 1) := by
  subst hp
  simp only [clsS, cnt2, ne_eq]
  refine ⟨?_, ?_⟩ <;> split_ifs <;> simp only [Fin.ext_iff, Fin.val_two] <;> lia

/-- Values at the four path ends. -/
lemma clsS_ends {n s p q x1 x2 : ℕ} (hs : 2 ≤ s) (hn : s + 2 ≤ n) :
    clsS s p q x1 x2 1 = ⟨x1 % 2, by lia⟩ ∧
    clsS s p q x1 x2 (s - 1) = ⟨(x1 + s + cnt2 p q 2 (s - 1)) % 2, by lia⟩ ∧
    clsS s p q x1 x2 (s + 1) = ⟨x2 % 2, by lia⟩ ∧
    clsS s p q x1 x2 (n - 1) = ⟨(x2 + (n - s) + cnt2 p q (s + 2) (n - 1)) % 2, by lia⟩ := by
  simp only [clsS, cnt2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> simp only [Fin.ext_iff] <;> lia

/-- Four values as a function on `Fin 4`. -/
def q4 {α : Type*} (x0 x1 x2 x3 : α) (k : Fin 4) : α :=
  if k.val = 0 then x0 else if k.val = 1 then x1 else if k.val = 2 then x2 else x3

/-- The local condition at a vertex: the four half-edges `e 0 … e 3` (`a` forward, `a` backward,
`b` forward, `b` backward) are paired by class, and two half-edges of one class differ in mark. -/
def Quad4 (e : Fin 4 → Fin 3 × Bool) : Prop :=
  (∀ k, ∃ k', k' ≠ k ∧ (e k').1 = (e k).1) ∧
    ∀ k k', k ≠ k' → (e k).1 = (e k').1 → (e k).2 ≠ (e k').2

section

variable {n : ℕ}

/-- **Bridge.** A colouring given by its `a`- and `b`-edges that satisfies the local condition at
every vertex, with class `2` only at vertices of `S`, is a pair colouring. -/
def pairColouringOfQuad {a b : ℕ} (hab : a ≠ b) (FA FB : ZMod n → Fin 3 × Bool)
    (S : Finset (ZMod n))
    (hq : ∀ w, Quad4 (q4 (FA w) (FA (w - (a : ℕ))) (FB w) (FB (w - (b : ℕ)))))
    (hs : ∀ w, (FA w).1 = 2 ∨ (FA (w - (a : ℕ))).1 = 2 ∨ (FB w).1 = 2 ∨ (FB (w - (b : ℕ))).1 = 2 →
      w ∈ S) :
    PairColouring n (a, b) S := by
  classical
  let f : ℕ → ZMod n → Fin 3 × Bool := fun j x => if j = a then FA x else FB x
  let jj : Fin 4 → ℕ := fun k => if k.val < 2 then a else b
  let ss : Fin 4 → Bool := fun k => decide (k.val % 2 = 0)
  have hk : ∀ w k, hc f w (jj k) (ss k) = q4 (FA w) (FA (w - (a : ℕ))) (FB w) (FB (w - (b : ℕ))) k := by
    intro w k; fin_cases k <;> simp [hc, f, jj, ss, q4, Ne.symm hab]
  have hidx : ∀ (j : ℕ) (σ : Bool), (j = a ∨ j = b) → ∃ k, jj k = j ∧ ss k = σ := by
    rintro j σ (rfl | rfl) <;> cases σ
    exacts [⟨1, by simp [jj, ss]⟩, ⟨0, by simp [jj, ss]⟩, ⟨3, by simp [jj, ss]⟩,
      ⟨2, by simp [jj, ss]⟩]
  have hjj : ∀ k, jj k = (a, b).1 ∨ jj k = (a, b).2 := by
    intro k; simp only [jj]; split_ifs <;> simp
  have hinj : ∀ k k', (jj k, ss k) = (jj k', ss k') → k = k' := by
    intro k k' h; fin_cases k <;> fin_cases k' <;> simp_all [jj, ss]
  refine ⟨f, ?_, ?_, ?_⟩
  · intro w j σ hj
    obtain ⟨k, rfl, rfl⟩ := hidx j σ hj
    obtain ⟨k', hne, hcl⟩ := (hq w).1 k
    refine ⟨jj k', ss k', hjj k', fun h => hne (hinj _ _ h), ?_⟩
    rw [hk, hk]; exact hcl
  · intro w j j' σ σ' hj hj' hne hcl
    obtain ⟨k, rfl, rfl⟩ := hidx j σ hj
    obtain ⟨k', rfl, rfl⟩ := hidx j' σ' hj'
    rw [hk, hk] at hcl ⊢
    exact (hq w).2 k k' (fun h => hne (by rw [h])) hcl
  · intro w j σ hj h2
    obtain ⟨k, rfl, rfl⟩ := hidx j σ hj
    rw [hk] at h2
    apply hs
    fin_cases k <;> simp_all [q4]

end

instance (e : Fin 4 → Fin 3 × Bool) : Decidable (Quad4 e) := by unfold Quad4; infer_instance

/-- Local pattern at an ordinary vertex, a cut end, or an inner vertex of a joining path: the
`a`-half-edges differ in class and each is paired with a `b`-half-edge of another mark. -/
lemma quad4_alt {x0 x1 y0 y1 : Fin 3} {m0 m1 n0 n1 : Bool} (hx : x0 ≠ x1)
    (hpair : (x0 = y0 ∧ x1 = y1 ∧ m0 ≠ n0 ∧ m1 ≠ n1) ∨ (x0 = y1 ∧ x1 = y0 ∧ m0 ≠ n1 ∧ m1 ≠ n0)) :
    Quad4 (q4 (x0, m0) (x1, m1) (y0, n0) (y1, n1)) := by
  revert x0 x1 y0 y1 m0 m1 n0 n1
  decide +kernel

/-- Local pattern at a straight vertex. -/
lemma quad4_straight {x y : Fin 3} {m0 m1 n0 n1 : Bool} (hxy : x ≠ y) (hm : m0 ≠ m1)
    (hn : n0 ≠ n1) : Quad4 (q4 (x, m0) (x, m1) (y, n0) (y, n1)) := by
  revert x y m0 m1 n0 n1
  decide +kernel

/-- Two alternating pairs of classes in `{0, 1}` are matched one way or the other. -/
lemma match01 {x0 x1 y0 y1 : Fin 3} (hx : x0 ≠ x1) (hx0 : x0 ≠ 2) (hx1 : x1 ≠ 2) (hy : y0 ≠ y1)
    (hy0 : y0 ≠ 2) (hy1 : y1 ≠ 2) : (x0 = y0 ∧ x1 = y1) ∨ (x0 = y1 ∧ x1 = y0) := by
  revert x0 x1 y0 y1; decide

/-- **Ordinary vertex.** Its `a`-position `i` and `b`-position `j` avoid the cut ends, the
straight positions and the joining paths. -/
lemma quad_ordinary {s t p q p' q' x1 x2 y1 y2 i j : ℕ} {EA EB : Finset ℕ}
    (hi0 : i ≠ 0) (hi1 : i ≠ 1) (his : i ≠ s) (his1 : i ≠ s + 1) (hip : i ≠ p) (hiq : i ≠ q)
    (hj0 : j ≠ 0) (hj1 : j ≠ 1) (hjt : j ≠ t) (hjt1 : j ≠ t + 1) (hjp : j ≠ p') (hjq : j ≠ q')
    (hiA : i ∉ EA) (hiA' : i - 1 ∉ EA) (hjB : j ∉ EB) (hjB' : j - 1 ∉ EB) :
    Quad4 (q4 (clsS s p q x1 x2 i, decide (i ∈ EA)) (clsS s p q x1 x2 (i - 1), decide (i - 1 ∈ EA))
      (clsS t p' q' y1 y2 j, !decide (j ∈ EB)) (clsS t p' q' y1 y2 (j - 1), !decide (j - 1 ∈ EB))) := by
  obtain ⟨a1, a2, a3⟩ := clsS_generic (x1 := x1) (x2 := x2) hi0 hi1 his his1 hip hiq
  obtain ⟨b1, b2, b3⟩ := clsS_generic (x1 := y1) (x2 := y2) hj0 hj1 hjt hjt1 hjp hjq
  apply quad4_alt a3
  simp only [hiA, hiA', hjB, hjB', decide_false, Bool.not_false, ne_eq, Bool.false_eq_true,
    not_false_eq_true, and_true]
  exact match01 a3 a1 a2 b3 b1 b2

/-- **Straight vertex.** `a`-position `p`, `b`-position `p'`; exactly one `a`-edge and exactly one
`b`-edge at it lie on the joining paths, and its `a`- and `b`-classes differ. -/
lemma quad_straight {s t p q p' q' x1 x2 y1 y2 : ℕ} {EA EB : Finset ℕ}
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hps : p ≠ s) (hps1 : p ≠ s + 1) (hpq : p ≠ q)
    (hp'0 : p' ≠ 0) (hp'1 : p' ≠ 1) (hp't : p' ≠ t) (hp't1 : p' ≠ t + 1) (hpq' : p' ≠ q')
    (hA : (p ∈ EA) ≠ (p - 1 ∈ EA)) (hB : (p' ∈ EB) ≠ (p' - 1 ∈ EB))
    (hxy : clsS s p q x1 x2 p ≠ clsS t p' q' y1 y2 p') :
    Quad4 (q4 (clsS s p q x1 x2 p, decide (p ∈ EA)) (clsS s p q x1 x2 (p - 1), decide (p - 1 ∈ EA))
      (clsS t p' q' y1 y2 p', !decide (p' ∈ EB))
      (clsS t p' q' y1 y2 (p' - 1), !decide (p' - 1 ∈ EB))) := by
  obtain ⟨-, a2⟩ := clsS_straight (x1 := x1) (x2 := x2) hp0 hp1 hps hps1 hpq rfl
  obtain ⟨-, b2⟩ := clsS_straight (x1 := y1) (x2 := y2) hp'0 hp'1 hp't hp't1 hpq' rfl
  rw [← a2, ← b2]
  apply quad4_straight hxy
  · simpa using hA
  · simpa using hB

lemma clsS_comm (s p q x1 x2 i : ℕ) : clsS s p q x1 x2 i = clsS s q p x1 x2 i := by
  simp only [clsS, cnt2]; split_ifs <;> rfl

section

variable {n : ℕ} [NeZero n]

/-- `a`-half-edges: class from the `a`-position, mark "on a joining path". -/
def stA (ua : (ZMod n)ˣ) (s p q x1 x2 : ℕ) (EA : Finset ℕ) (x : ZMod n) : Fin 3 × Bool :=
  (clsS s p q x1 x2 (pos ua x), decide (pos ua x ∈ EA))

/-- `b`-half-edges: class from the `b`-position, mark "not on a joining path". -/
def stB (ub : (ZMod n)ˣ) (t p q y1 y2 : ℕ) (EB : Finset ℕ) (x : ZMod n) : Fin 3 × Bool :=
  (clsS t p q y1 y2 (pos ub x), !decide (pos ub x ∈ EB))

lemma pos_sub_nat {a : ℕ} (ua : (ZMod n)ˣ) (hua : (ua : ZMod n) = a) (w : ZMod n) :
    pos ua (w - (a : ℕ)) = prevPos n (pos ua w) := by
  rw [← hua, pos_sub]; rfl

end

/-- A pair colouring does not depend on the order of the pair. -/
def PairColouring.swap {n : ℕ} {a b : ℕ} {S : Finset (ZMod n)} (F : PairColouring n (a, b) S) :
    PairColouring n (b, a) S where
  f := F.f
  partner := fun w j σ hj => by
    obtain ⟨j', σ', hj', hne, hcl⟩ := F.partner w j σ (by simpa [or_comm] using hj)
    exact ⟨j', σ', by simpa [or_comm] using hj', hne, hcl⟩
  distinct := fun w j j' σ σ' hj hj' => F.distinct w j j' σ σ' (by simpa [or_comm] using hj)
    (by simpa [or_comm] using hj')
  support := fun w j σ hj => F.support w j σ (by simpa [or_comm] using hj)

section

variable {n : ℕ} [NeZero n]

/-- Hypothesis on an ordinary vertex: positions away from every special value. -/
def Ordinary (s t p q p' q' : ℕ) (EA EB : Finset ℕ) (i j : ℕ) : Prop :=
  i ≠ 0 ∧ i ≠ 1 ∧ i ≠ s ∧ i ≠ s + 1 ∧ i ≠ p ∧ i ≠ q ∧
  j ≠ 0 ∧ j ≠ 1 ∧ j ≠ t ∧ j ≠ t + 1 ∧ j ≠ p' ∧ j ≠ q' ∧
  i ∉ EA ∧ i - 1 ∉ EA ∧ j ∉ EB ∧ j - 1 ∉ EB

/-- **Main construction.** Checking the finitely many special vertices `V` suffices. -/
def straightColouring {a b : ℕ} (hab : a ≠ b) (ua ub : (ZMod n)ˣ) (hua : (ua : ZMod n) = a)
    (hub : (ub : ZMod n) = b) (s t p q p' q' x1 x2 y1 y2 : ℕ) (EA EB : Finset ℕ)
    (S V : Finset (ZMod n))
    (hV : ∀ w ∈ V, Quad4 (q4 (stA ua s p q x1 x2 EA w) (stA ua s p q x1 x2 EA (w - (a : ℕ)))
      (stB ub t p' q' y1 y2 EB w) (stB ub t p' q' y1 y2 EB (w - (b : ℕ)))))
    (hVS : ∀ w ∈ V, (stA ua s p q x1 x2 EA w).1 = 2 ∨ (stA ua s p q x1 x2 EA (w - (a : ℕ))).1 = 2 ∨
      (stB ub t p' q' y1 y2 EB w).1 = 2 ∨ (stB ub t p' q' y1 y2 EB (w - (b : ℕ))).1 = 2 → w ∈ S)
    (hgen : ∀ w, w ∉ V → Ordinary s t p q p' q' EA EB (pos ua w) (pos ub w)) :
    PairColouring n (a, b) S := by
  classical
  have hprev : ∀ w, w ∉ V → pos ua (w - (a : ℕ)) = pos ua w - 1 ∧
      pos ub (w - (b : ℕ)) = pos ub w - 1 := by
    intro w hw
    obtain ⟨h0, -, -, -, -, -, h0', -⟩ := hgen w hw
    rw [pos_sub_nat ua hua, pos_sub_nat ub hub]
    simp [prevPos, h0, h0']
  refine pairColouringOfQuad hab (stA ua s p q x1 x2 EA) (stB ub t p' q' y1 y2 EB) S
    (fun w => ?_) (fun w hw2 => ?_)
  · by_cases hw : w ∈ V
    · exact hV w hw
    · obtain ⟨e1, e2⟩ := hprev w hw
      obtain ⟨i0, i1, is, is1, ip, iq, j0, j1, jt, jt1, jp, jq, iA, iA', jB, jB'⟩ := hgen w hw
      simp only [stA, stB, e1, e2]
      exact quad_ordinary i0 i1 is is1 ip iq j0 j1 jt jt1 jp jq iA iA' jB jB'
  · by_cases hw : w ∈ V
    · exact hVS w hw hw2
    · exfalso
      obtain ⟨e1, e2⟩ := hprev w hw
      obtain ⟨i0, i1, is, is1, ip, iq, j0, j1, jt, jt1, jp, jq, -⟩ := hgen w hw
      obtain ⟨a1, a2, -⟩ := clsS_generic (x1 := x1) (x2 := x2) i0 i1 is is1 ip iq
      obtain ⟨b1, b2, -⟩ := clsS_generic (x1 := y1) (x2 := y2) j0 j1 jt jt1 jp jq
      simp only [stA, stB, e1, e2] at hw2
      rcases hw2 with h | h | h | h
      exacts [a1 h, a2 h, b1 h, b2 h]

end

section

variable {n : ℕ} [NeZero n]

lemma pos_natCast_mul (u : (ZMod n)ˣ) {m : ℕ} (hm : m < n) : pos u ((m : ZMod n) * u) = m :=
  (pos_eq_iff u _ m hm).mpr rfl

/-- Forbidden `a`-positions for an ordinary vertex. -/
def ForbA (s p q : ℕ) (EA : Finset ℕ) (k : ℕ) : Prop :=
  k = 0 ∨ k = 1 ∨ k = s ∨ k = s + 1 ∨ k = p ∨ k = q ∨ k ∈ EA ∨ k - 1 ∈ EA

/-- **Positional form.** The special vertices are listed by their pairs (`a`-position,
`b`-position); everything to check is arithmetic on positions. -/
def straightColouringPos {a b : ℕ} (hab : a ≠ b) (ua ub : (ZMod n)ˣ) (hua : (ua : ZMod n) = a)
    (hub : (ub : ZMod n) = b) (s t p q p' q' x1 x2 y1 y2 : ℕ) (hsab : (s : ZMod n) * a = b)
    (EA EB : Finset ℕ) (L : Finset (ℕ × ℕ)) (S : Finset (ZMod n))
    (hL : ∀ ij ∈ L, ij.1 < n ∧ ij.2 < n ∧ (ij.1 : ZMod n) = (ij.2 : ZMod n) * s)
    (hQ : ∀ ij ∈ L, Quad4 (q4 (clsS s p q x1 x2 ij.1, decide (ij.1 ∈ EA))
      (clsS s p q x1 x2 (prevPos n ij.1), decide (prevPos n ij.1 ∈ EA))
      (clsS t p' q' y1 y2 ij.2, !decide (ij.2 ∈ EB))
      (clsS t p' q' y1 y2 (prevPos n ij.2), !decide (prevPos n ij.2 ∈ EB))))
    (hS : ∀ ij ∈ L, (clsS s p q x1 x2 ij.1 = 2 ∨ clsS s p q x1 x2 (prevPos n ij.1) = 2 ∨
      clsS t p' q' y1 y2 ij.2 = 2 ∨ clsS t p' q' y1 y2 (prevPos n ij.2) = 2) →
      (ij.1 : ZMod n) * a ∈ S)
    (hA : ∀ k < n, ForbA s p q EA k → ∃ j, (k, j) ∈ L)
    (hB : ∀ k < n, ForbA t p' q' EB k → ∃ i, (i, k) ∈ L) :
    PairColouring n (a, b) S := by
  classical
  -- the vertex with positions `(i, j)`
  have hvb : ∀ ij ∈ L, (ij.1 : ZMod n) * a = (ij.2 : ZMod n) * b := by
    intro ij h; rw [(hL ij h).2.2, ← hsab]; ring
  have posA : ∀ ij ∈ L, pos ua ((ij.1 : ZMod n) * a) = ij.1 := by
    intro ij h; rw [← hua]; exact pos_natCast_mul ua (hL ij h).1
  have posB : ∀ ij ∈ L, pos ub ((ij.1 : ZMod n) * a) = ij.2 := by
    intro ij h; rw [hvb ij h, ← hub]; exact pos_natCast_mul ub (hL ij h).2.1
  refine straightColouring hab ua ub hua hub s t p q p' q' x1 x2 y1 y2 EA EB S
    (L.image fun ij => (ij.1 : ZMod n) * a) ?_ ?_ ?_
  · intro w hw
    obtain ⟨ij, h, rfl⟩ := Finset.mem_image.mp hw
    simp only [stA, stB, pos_sub_nat ua hua, pos_sub_nat ub hub, posA ij h, posB ij h]
    exact hQ ij h
  · intro w hw h2
    obtain ⟨ij, h, rfl⟩ := Finset.mem_image.mp hw
    simp only [stA, stB, pos_sub_nat ua hua, pos_sub_nat ub hub, posA ij h, posB ij h] at h2
    exact hS ij h h2
  · intro w hw
    have hwA : ¬ ForbA s p q EA (pos ua w) := by
      intro hf
      obtain ⟨j, hj⟩ := hA _ (pos_lt ua w) hf
      apply hw
      refine Finset.mem_image.mpr ⟨_, hj, ?_⟩
      simp only
      rw [← hua]; exact natCast_pos_mul ua w
    have hwB : ¬ ForbA t p' q' EB (pos ub w) := by
      intro hf
      obtain ⟨i, hi⟩ := hB _ (pos_lt ub w) hf
      apply hw
      refine Finset.mem_image.mpr ⟨_, hi, ?_⟩
      simp only
      rw [hvb _ hi, ← hub]; exact natCast_pos_mul ub w
    simp only [ForbA, not_or] at hwA hwB
    obtain ⟨a0, a1, as, as1, ap, aq, aE, aE'⟩ := hwA
    obtain ⟨b0, b1, bt, bt1, bp, bq, bE, bE'⟩ := hwB
    exact ⟨a0, a1, as, as1, ap, aq, b0, b1, bt, bt1, bp, bq, aE, aE', bE, bE'⟩

end

/-- Evaluate a class `clsS … i` at a position given by linear arithmetic. -/
macro "cls_tac" : tactic => `(tactic| (unfold clsS cnt2; split_ifs <;>
  first | rfl | (exfalso; lia) | (apply Fin.ext; simp <;> lia) | (apply Fin.ext; lia)))

/-- Decide membership of a position in a small explicit set. -/
macro "mem_tac" : tactic => `(tactic| (simp only [Finset.mem_insert, Finset.mem_singleton,
  decide_eq_true_eq, decide_eq_false_iff_not, not_or] <;> lia))


end EcdCirculants
