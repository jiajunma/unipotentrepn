import CombUnipotent.Theory.GoodIntegralOscillatorSkewExclusion
import CombUnipotent.Theory.GoodIntegralOscillatorSkewDegree
import CombUnipotent.AC.HomModel

/-! # Row and column degrees on the rectangular diagonal -/

namespace BMSZ.AC.TypeA
open BMSZ
open MvPolynomial
open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer
open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer.Skew
open scoped Classical
set_option maxHeartbeats 600000

/-- Corresponding diagonal entries contribute equally to the two Euler sums. -/
theorem matching_degrees {N n : ℕ} (hn : n ≤ N) (m : (Fin N × Fin n) →₀ ℕ)
    (h : ∀ (i : Fin N) (a : Fin n), i.val ≠ a.val → m (i,a) = 0)
    (a : Fin n) :
  (∑ b, m (a.castLE hn,b)) = ∑ i, m (i,a) := by
  classical
  calc
    (∑ b, m (a.castLE hn, b)) = m (a.castLE hn, a) := by
      apply Finset.sum_eq_single_of_mem a (Finset.mem_univ a)
      intro b _ hb
      apply h
      intro hab
      apply hb
      apply Fin.ext
      simpa using hab.symm
    _ = ∑ i, m (i, a) := by
      symm
      apply Finset.sum_eq_single_of_mem (a.castLE hn) (Finset.mem_univ _)
      intro i _ hi
      apply h
      intro hia
      apply hi
      apply Fin.ext
      simpa using hia

end BMSZ.AC.TypeA
