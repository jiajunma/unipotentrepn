import CombUnipotent.Orbit.Eigenflag.LinearModel
import CombUnipotent.LeviExtension.MatrixChartEntryEval

/-! # The two algebra homomorphisms agree on polynomial generators -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
variable {Ω ι : Type} [Field Ω] [Algebra ℂ Ω] (u v : ι → ℂ)

/-- The two algebra homomorphisms agree on polynomial generators. -/
theorem regular_path_time (c : Ω) :
    (MvPolynomial.aeval (fun _ : Unit ↦ c)).comp
      (MvPolynomial.aeval
        (fun i ↦ MvPolynomial.C (u i) + MvPolynomial.X () * MvPolynomial.C (v i))) =
      MvPolynomial.aeval
        (fun i ↦ algebraMap ℂ Ω (u i) + c * algebraMap ℂ Ω (v i)) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, map_mul, MvPolynomial.aeval_C]

end BMSZ.Theory.LeviExtension.CompactBase
