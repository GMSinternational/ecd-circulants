import EcdCirculants.Instances.Six13
import EcdCirculants.Instances.Six15
import EcdCirculants.Instances.Six17
import EcdCirculants.Instances.Six19
import EcdCirculants.Instances.Six21
import EcdCirculants.Instances.Six23

/-! # The property `AvoidsTwo` for six jumps and `n ≤ 23` -/

namespace EcdCirculants

/-- **Six jumps and `n ≤ 23`.** For six connected jumps and odd `n ≤ 23` (so `n ≥ 13`), the last class of
a colouring can avoid any two vertices.

**6つのジャンプ、`n ≤ 23`。** 奇数位数 `n ≤ 23`（したがって `n ≥ 13`）の連結な12正則の巡回グラフでは、
どの2頂点も、彩色の最後の類が通らないようにできる。 -/
theorem avoidsTwo_twelve_small {n : ℕ} {J : Finset ℕ} (hJ : GoodJumps n J) (hcard : J.card = 6)
    (hg : Nat.gcd n (J.gcd id) = 1) (h23 : n ≤ 23) : AvoidsTwo n J := by
  have hno : n % 2 = 1 := Nat.odd_iff.mp hJ.odd
  have h13 : 13 ≤ n := by
    have hsub : J ⊆ Finset.Icc 1 (n / 2) := fun j hj =>
      Finset.mem_Icc.mpr ⟨hJ.pos j hj, by have := hJ.lt j hj; lia⟩
    have := Finset.card_le_card hsub
    rw [hcard, Nat.card_Icc] at this
    lia
  have hn : n = 13 ∨ n = 15 ∨ n = 17 ∨ n = 19 ∨ n = 21 ∨ n = 23 := by lia
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoidsTwo_of_six_certs (k := 6) rfl _ sixCerts13_ok sixCerts13_cover hJ hcard hg
  · exact avoidsTwo_of_six_certs (k := 7) rfl _ sixCerts15_ok sixCerts15_cover hJ hcard hg
  · exact avoidsTwo_of_six_certs (k := 8) rfl _ sixCerts17_ok sixCerts17_cover hJ hcard hg
  · exact avoidsTwo_of_six_certs (k := 9) rfl _ sixCerts19_ok sixCerts19_cover hJ hcard hg
  · exact avoidsTwo_of_six_certs (k := 10) rfl _ sixCerts21_ok sixCerts21_cover hJ hcard hg
  · exact avoidsTwo_of_six_certs (k := 11) rfl _ sixCerts23_ok sixCerts23_cover hJ hcard hg

end EcdCirculants
