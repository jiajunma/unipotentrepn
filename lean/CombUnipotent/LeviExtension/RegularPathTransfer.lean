import CombUnipotent.Orbit.Eigenflag.LinearModel
import CombUnipotent.LeviExtension.RegularPathZero
import CombUnipotent.LeviExtension.RegularPathSpecialize
import CombUnipotent.LeviExtension.MatrixChartEntryEval

/-! # Transfer the vanishing along the complex regular path to an arbitrary scalar point -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
variable {Ω ι : Type} [Field Ω] [Algebra ℂ Ω] (u v : ι → ℂ)

/-- Transfer the vanishing along the complex regular path to an arbitrary scalar point. -/
theorem regular_path_transfer (F : MvPolynomial ι ℂ) (hF : ∀ a : ℂ, MvPolynomial.aeval (fun i ↦ u i + a * v i) F = 0) (c : Ω) : MvPolynomial.aeval (fun i ↦ algebraMap ℂ Ω (u i) + c * algebraMap ℂ Ω (v i)) F = 0 := by
  have hP := regular_path_zero (u := u) (v := v) F hF
  rw [← regular_path_specialize (Ω := Ω) (u := u) (v := v) F c, hP]
  exact map_zero _

end BMSZ.Theory.LeviExtension.CompactBase
