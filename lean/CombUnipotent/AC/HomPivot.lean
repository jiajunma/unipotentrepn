import CombUnipotent.Theory.GoodIntegralOscillatorSkewExclusion
import CombUnipotent.Theory.GoodIntegralOscillatorSkewDegree
import CombUnipotent.AC.HomModel

/-! # The unique diagonal term in a raising direction -/

namespace BMSZ.AC.TypeA
open BMSZ
open MvPolynomial
open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer
open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer.Skew
open scoped Classical
set_option maxHeartbeats 600000

/-- Exclude a nonpivot entry when one term moves it onto the chosen diagonal. -/
theorem pivot_exclusion {ι α : Type} [Fintype ι] [Fintype α] {D : ι → Prop}
    {p : Poly ι} {m : ι →₀ ℕ} (h : Lead D p m)
    (i j : α → ι) (s : α)
    (hi : D (i s)) (hj : ¬ D (j s)) (hoff : ∀ t, t ≠ s → ¬ D (i t))
    (hz : (∑ t, pderiv (j t) p * X (i t)) = 0) :
  m (j s) = 0 := by
  by_contra hm
  obtain ⟨d, rfl⟩ := Skew.cut hm
  have hlt := Skew.advance hj hi d
  have hsum : (∑ t, (pderiv (j t) p * X (i t)).coeff (d + Finsupp.single (i s) 1)) = (0 : ℂ) := by
    have h0 := congrArg (fun q : Poly ι ↦ q.coeff (d + Finsupp.single (i s) 1)) hz
    simpa [MvPolynomial.coeff_sum] using h0
  have ht (t : α) (_ht : t ∈ Finset.univ) (hts : t ≠ s) :
      (pderiv (j t) p * X (i t)).coeff (d + Finsupp.single (i s) 1) = 0 :=
    Skew.exclusion h hlt (hoff t hts) (j t)
  rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ _) ht, coeff_mul_X] at hsum
  exact (Skew.detected p d (j s)).mpr h.1 hsum

end BMSZ.AC.TypeA
