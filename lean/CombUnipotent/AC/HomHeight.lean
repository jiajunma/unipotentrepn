import CombUnipotent.Theory.GoodIntegralOscillatorSkewExclusion
import CombUnipotent.Theory.GoodIntegralOscillatorSkewDegree
import CombUnipotent.AC.HomModel

/-! # Preceding terms for the transpose field -/

namespace BMSZ.AC.TypeA
open BMSZ
open MvPolynomial
open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer
open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer.Skew
open scoped Classical
set_option maxHeartbeats 600000

/-- A contributing coefficient before applying the transpose has strictly smaller height. -/
theorem preceding_term {ι : Type} (w : ι → ℕ) [Fintype ι] {p : Poly ι}
    {i j : ι} {m : ι →₀ ℕ} (hij : w i < w j)
    (h : (pderiv i p * X j).coeff m ≠ 0) :
  ∃ d, p.coeff d ≠ 0 ∧ (∑ t, w t * d t) < (∑ t, w t * m t) := by
  have hj : m j ≠ 0 := by
    intro hj0
    simp [coeff_mul_X', Finsupp.mem_support_iff, hj0] at h
  obtain ⟨r, rfl⟩ := Skew.cut hj
  rw [coeff_mul_X, Skew.detected] at h
  refine ⟨r + Finsupp.single i 1, h, ?_⟩
  have hs (x : ι) : (∑ t, w t * (Finsupp.single x (1 : ℕ)) t) = w x := by
    simp [Finsupp.single_apply, mul_ite]
  simp only [Finsupp.add_apply, Nat.mul_add, Finset.sum_add_distrib, hs]
  exact Nat.add_lt_add_left hij _

end BMSZ.AC.TypeA
