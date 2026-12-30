import CombUnipotent.Theory.GoodIntegralOscillatorMotionPartial
import CombUnipotent.AC.HomSigns

/-! # Composition of two linear substitutions -/

namespace BMSZ.AC.TypeA.HomCompact
open BMSZ
open MvPolynomial Matrix Module
open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer
open scoped Classical
set_option maxHeartbeats 600000

/-- The substitution on generators extends in the same order to arbitrary words. -/
theorem compose_coordinates {ι : Type} [Fintype ι] (A B : Matrix ι ι ℂ) (p : Poly ι) :
  Motion.apply (A * B) p = Motion.apply A (Motion.apply B p) := by
  have h : Motion.apply (A * B) = (Motion.apply A).comp (Motion.apply B) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, Motion.apply, aeval_X, Motion.coordinate,
      Matrix.mul_apply, map_sum, map_smul, Finset.sum_smul, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  simpa only [AlgHom.comp_apply] using
    (congrArg (fun f : Poly ι →ₐ[ℂ] Poly ι => f p) h)

end BMSZ.AC.TypeA.HomCompact
