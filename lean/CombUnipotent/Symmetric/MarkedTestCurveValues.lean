import CombUnipotent.Annihilator.HarishChandra
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Real and complex derivatives of a pair of tests -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV
open scoped Manifold LieGroup ContDiff

theorem complex_real_expansion (F : ℂ →L[ℝ] ℂ) (t : ℂ) :
    F t = (t.re : ℂ) * F 1 + (t.im : ℂ) * F Complex.I := by
  have h : t.re • (1 : ℂ) + t.im • Complex.I = t := by
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  calc
    F t = F (t.re • (1 : ℂ) + t.im • Complex.I) := congrArg F h.symm
    _ = (t.re : ℂ) * F 1 + (t.im : ℂ) * F Complex.I := by
      rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]

theorem complex_times_scalar (d t : ℂ) :
    (t.re : ℂ) * d + (t.im : ℂ) * (Complex.I * d) = t * d := by rw [← mul_assoc, ← add_mul, Complex.re_add_im]

theorem real_derivative_values {f : ℂ → ℂ} {d : ℂ} {F : ℂ →L[ℝ] ℂ} (hr : HasFDerivAt f F 0)
    (hc : HasDerivAt f d 0) :
    F 1 = d ∧ F Complex.I = Complex.I * d := by
  have hF := hr.unique (hc.hasFDerivAt.restrictScalars ℝ)
  rw [hF]
  constructor
  · change (1 : ℂ) * d = d
    exact one_mul d
  · rfl

theorem complex_of_real_derivative {f : ℂ → ℂ} {d : ℂ} {F : ℂ →L[ℝ] ℂ} (h : HasFDerivAt f F 0)
    (he : ∀ t, F t = t * d) :
    HasDerivAt f d 0 := by
  rw [hasDerivAt_iff_hasFDerivAt]
  apply hasFDerivAt_of_restrictScalars ℝ h
  exact ContinuousLinearMap.ext fun t ↦ (he t).symm

theorem complex_test_apply (D E : ℂ →L[ℝ] ℝ) (t : ℂ) :
    (Complex.ofRealCLM.comp D + Complex.I • (Complex.ofRealCLM.comp E)) t = (D t : ℂ) + Complex.I * E t := by
  rfl

theorem map_test_velocity {A B : SmoothGroup} (r : SmoothGroup.Map A B) (X : A.lie) (p : ℂ → A.G)
    (t : ℂ) (u : B.Test) (D : ℂ →L[ℝ] ℝ)
    (hd : HasFDerivAt (fun z ↦ (u.comp ⟨r.hom, r.smooth⟩) (p z)) D 0)
    (he : D t = X (u.comp ⟨r.hom, r.smooth⟩) 1) :
    HasFDerivAt (fun z ↦ u (r.hom (p z))) D 0 ∧ D t = r.diff X u 1 := by
  exact ⟨hd, he.trans (r.chain X u).symm⟩

theorem imaginary_coefficient {L U : Type} [AddCommGroup L] [Module ℂ L] [AddCommGroup U]
    [Module ℂ U] (D : L →ₗ[ℂ] End ℂ U) (f : Dual ℂ U) (v : U) (a b : L) (h : b = Complex.I • a) :
    f (D b v) = Complex.I * f (D a v) := by
  rw [h, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul]

end BMSZ.Counting.Symmetric.Marked.Cartan
