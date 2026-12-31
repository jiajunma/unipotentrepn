import CombUnipotent.LeviExtension.PencilFibreKernel
import CombUnipotent.LeviExtension.PencilColumnSign
import CombUnipotent.LeviExtension.PencilStringResidual
import CombUnipotent.Analysis.IntegralMarkOrbitEndpoints
import CombUnipotent.Analysis.IntegralMarkOrbitClassification

/-! # The fibre sign summands give the total fibre dimension -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ} (A : StringFamily Q l)
    (w : Fin l → ℕ) {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (C : ClassicalSpace W) (y : End ℂ W)
    (r : (∀ i : Fin l, Fin (w i) → (A.M i).V) ≃ₗ[ℂ] W)
    (n : ℕ) (a : ℂ)

/-- The fibre sign summands give the total fibre dimension. -/
theorem pencil_fibre_sign (i : Fin l) :
    (if n < w i then finrank ℂ ((A.M i).space.S.eigenspace 1) else 0) +
        (if n < w i then finrank ℂ ((A.M i).space.S.eigenspace (-1)) else 0) =
      if n < w i then finrank ℂ (A.M i).V else 0 := by
  by_cases h : n < w i
  · simp only [if_pos h]
    exact (A.M i).space.gradingSignature_sum
  · simp [h]

end BMSZ.Theory.LeviExtension.Effective
