import EcdCirculants.BlockCover
import EcdCirculants.StrongOne

/-!
# Six jumps and small orders: certificates for the property `AvoidsTwo`

A certificate `(Q, JR)` is a colouring of `C_m(L)`, `|L| = 6`, with six classes and a last class on the
vertices in `Q`, where `2 |Q| < m`.  The last class can then be translated away from any two vertices.
`avoidsTwo_of_six_certs` extends this from representatives to all connected sets of six jumps.
-/

namespace EcdCirculants

/-- The check of one certificate `(Q, JR)`. -/
def sixOk (m : ℕ) (e : List ℕ × List (ℕ × ℕ)) : Bool :=
  blockCheck m 6 e.1 e.2 && decide ((e.2.map Prod.fst).Nodup) &&
    (e.2.all fun p => decide (p.1 ≤ m)) && decide (2 * e.1.length < m)

/-- Every connected set of six jumps at most `k` has a unit multiple with a mask in `B`. -/
def sixCover (m k B : ℕ) : Bool :=
  (List.range (k + 1)).all fun f => (List.range f).all fun e => (List.range e).all fun d =>
    (List.range d).all fun c => (List.range c).all fun b => (List.range b).all fun a =>
      decide (a = 0) ||
        (decide (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd m a) b) c) d) e) f ≠ 1) ||
          (List.range m).any fun u => decide (Nat.gcd u m = 1) &&
            B.testBit (mask [nf m (u * a), nf m (u * b), nf m (u * c), nf m (u * d), nf m (u * e),
              nf m (u * f)]))

/-- **Representatives suffice.** -/
theorem avoidsTwo_of_six_certs {m k : ℕ} (hk : m = 2 * k + 1)
    (E : List (List ℕ × List (ℕ × ℕ))) (hE : E.all (sixOk m) = true)
    (hcov : sixCover m k (mask (E.map fun e => mask (e.2.map Prod.fst))) = true)
    {J : Finset ℕ} (hJ : GoodJumps m J) (hcard : J.card = 6) (hcon : Nat.gcd m (J.gcd id) = 1) :
    AvoidsTwo m J := by
  classical
  have : NeZero m := ⟨by lia⟩
  let e := J.orderEmbOfFin hcard
  have hmem : ∀ i, e i ∈ J := fun i => J.orderEmbOfFin_mem hcard i
  have hsurj : ∀ l ∈ J, l = e 0 ∨ l = e 1 ∨ l = e 2 ∨ l = e 3 ∨ l = e 4 ∨ l = e 5 := fun l hl => by
    have : l ∈ Set.range e := by rw [Finset.range_orderEmbOfFin J hcard]; exact hl
    obtain ⟨i, rfl⟩ := this
    fin_cases i <;> simp
  have h01 : e 0 < e 1 := e.strictMono (by decide)
  have h12 : e 1 < e 2 := e.strictMono (by decide)
  have h23 : e 2 < e 3 := e.strictMono (by decide)
  have h34 : e 3 < e 4 := e.strictMono (by decide)
  have h45 : e 4 < e 5 := e.strictMono (by decide)
  have h5 : e 5 < k + 1 := by have := hJ.lt _ (hmem 5); lia
  have h0 : e 0 ≠ 0 := (hJ.pos _ (hmem 0)).ne'
  have hg : Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd m (e 0)) (e 1)) (e 2)) (e 3)) (e 4))
      (e 5) = 1 := by
    have d5 := Nat.gcd_dvd_left (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd m (e 0)) (e 1)) (e 2))
      (e 3)) (e 4)) (e 5)
    have d4 := d5.trans (Nat.gcd_dvd_left _ _)
    have d3 := d4.trans (Nat.gcd_dvd_left _ _)
    have d2 := d3.trans (Nat.gcd_dvd_left _ _)
    have d1 := d2.trans (Nat.gcd_dvd_left _ _)
    refine Nat.dvd_one.mp (hcon ▸ Nat.dvd_gcd (d1.trans (Nat.gcd_dvd_left _ _))
      (Finset.dvd_gcd fun l hl => ?_))
    rcases hsurj l hl with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [d1.trans (Nat.gcd_dvd_right _ _), d2.trans (Nat.gcd_dvd_right _ _),
      d3.trans (Nat.gcd_dvd_right _ _), d4.trans (Nat.gcd_dvd_right _ _),
      d5.trans (Nat.gcd_dvd_right _ _), Nat.gcd_dvd_right _ _]
  simp only [sixCover, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at hcov
  have c1 := ((hcov _ h5 _ h45 _ h34 _ h23 _ h12 _ h01).resolve_left h0).resolve_left
    fun h => h hg
  obtain ⟨u, -, hu⟩ := List.any_eq_true.mp c1
  rw [Bool.and_eq_true, decide_eq_true_eq, testBit_mask, decide_eq_true_eq] at hu
  obtain ⟨hu, hB⟩ := hu
  obtain ⟨x, hx, hxm⟩ := List.mem_map.mp hB
  have hx' := List.all_eq_true.mp hE x hx
  simp only [sixOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hx'
  obtain ⟨⟨⟨x1, x2⟩, x3⟩, x4⟩ := hx'
  let F := BlockColouring.ofCheck (by norm_num) x2 x3 x1
  obtain ⟨S, hS, hF⟩ := F.exists_scale (J' := J) hu (fun j hj => ⟨hJ.pos j hj, hJ.lt j hj⟩) (fun j => by
    have h1 := congrArg (fun y => y.testBit j) hxm
    simp only [testBit_mask, decide_eq_decide] at h1
    rw [List.mem_toFinset, h1]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h | h | h | h | h | h)
      exacts [⟨_, hmem 0, h.symm⟩, ⟨_, hmem 1, h.symm⟩, ⟨_, hmem 2, h.symm⟩, ⟨_, hmem 3, h.symm⟩,
        ⟨_, hmem 4, h.symm⟩, ⟨_, hmem 5, h.symm⟩]
    · rintro ⟨l, hl, h⟩
      rcases hsurj l hl with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Or.inl h.symm, Or.inr (Or.inl h.symm), Or.inr (Or.inr (Or.inl h.symm)),
        Or.inr (Or.inr (Or.inr (Or.inl h.symm))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.symm)))),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h.symm))))])
  rw [← hcard] at hF
  obtain ⟨H⟩ := hF
  refine avoidsTwo_of_card H ?_
  have h1 := hS.trans (List.toFinset_card_le _)
  rw [List.length_map] at h1
  lia

end EcdCirculants
