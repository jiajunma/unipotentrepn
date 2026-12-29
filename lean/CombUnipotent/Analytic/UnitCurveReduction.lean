import CombUnipotent.Analytic.UnitGeometry
import CombUnipotent.Analytic.RegularActions
import CombUnipotent.Analytic.UnitConjugation
import CombUnipotent.Analytic.UnitLines
import CombUnipotent.Analytic.UnitLocal
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Evaluation of the left exponential and cancellation of the differential equation -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem exp_leftOp_apply {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] (x v : R) :
    NormedSpace.exp (leftOp x) v = NormedSpace.exp x * v := by
  have hT := hasSum_apply (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (leftOp x)) v
  apply hT.unique
  change HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ • ((leftOp x ^ n) v))
    (NormedSpace.exp x * v)
  simpa only [leftOp_pow, smul_mul_assoc] using!
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) x).mul_right v

theorem curve_ode_cancel {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] {S : Type*}
    [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S] (φ : Rˣ →* Sˣ) (x : R) (v : S) (t : ℂ)
    (hd : HasDerivAt (unitCurve φ x) (unitCurve φ x t * v) t) :
    HasDerivAt (fun z : ℂ => unitCurve φ x z * NormedSpace.exp (z • (-v))) 0 t := by
  have d := hd.mul (hasDerivAt_exp_smul_const' (-v) t)
  simp only [mul_assoc, neg_mul, mul_neg, add_neg_cancel] at d
  exact d

end BMSZ.Counting.Analytic
