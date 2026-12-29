import CombUnipotent.Annihilator.HarishChandra
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Derivatives of pulled back real tests -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV
open scoped Manifold LieGroup ContDiff

theorem real_test_cast {f : ℂ → ℝ} {D : ℂ →L[ℝ] ℝ} (hf : HasFDerivAt f D 0) :
    HasFDerivAt (fun t ↦ (f t : ℂ)) (Complex.ofRealCLM.comp D) 0 := by
  exact (Complex.ofRealCLM.hasFDerivAt (x := f 0)).comp 0 hf

theorem complex_test_join {u v : ℂ → ℂ} {D E : ℂ →L[ℝ] ℂ} (hu : HasFDerivAt u D 0)
    (hv : HasFDerivAt v E 0) :
    HasFDerivAt (fun t ↦ u t + Complex.I * v t) (D + Complex.I • E) 0 := by
  exact hu.add (hv.const_smul Complex.I)

end BMSZ.Counting.Symmetric.Marked.Cartan
