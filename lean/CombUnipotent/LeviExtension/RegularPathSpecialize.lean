import CombUnipotent.Orbit.Eigenflag.LinearModel
import CombUnipotent.LeviExtension.RegularPathTime
import CombUnipotent.LeviExtension.MatrixChartEntryEval

/-! # Substitution and then evaluation equals direct substitution -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
variable {Ω ι : Type} [Field Ω] [Algebra ℂ Ω] (u v : ι → ℂ)

/-- Substitution and then evaluation equals direct substitution. -/
theorem regular_path_specialize (F : MvPolynomial ι ℂ) (c : Ω) :
    MvPolynomial.aeval (fun _ : Unit ↦ c)
        (MvPolynomial.aeval (fun i ↦ (MvPolynomial.C (u i) + MvPolynomial.X () * MvPolynomial.C (v i))) F) =
      MvPolynomial.aeval (fun i ↦ algebraMap ℂ Ω (u i) + c * algebraMap ℂ Ω (v i)) F := by
  have hcomp :
      (MvPolynomial.aeval (fun _ : Unit ↦ c)).comp
          (MvPolynomial.aeval
            (fun i ↦ MvPolynomial.C (u i) + MvPolynomial.X () * MvPolynomial.C (v i))) =
        MvPolynomial.aeval
          (fun i ↦ algebraMap ℂ Ω (u i) + c * algebraMap ℂ Ω (v i)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, map_mul,
      MvPolynomial.aeval_C]
  simpa only [AlgHom.comp_apply] using
    congrArg (fun g : MvPolynomial ι ℂ →ₐ[ℂ] Ω => g F) hcomp

end BMSZ.Theory.LeviExtension.CompactBase
