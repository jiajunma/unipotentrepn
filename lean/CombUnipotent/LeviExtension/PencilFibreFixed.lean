import CombUnipotent.LeviExtension.PencilFibreChart
import CombUnipotent.LeviExtension.PencilFibreNormalized
import CombUnipotent.LeviExtension.PencilResidualRow
import CombUnipotent.LeviExtension.PencilColumnSign
import CombUnipotent.LeviExtension.PencilStringResidual
import CombUnipotent.LeviExtension.PencilFibreKernel
import CombUnipotent.Analysis.IntegralMarkOrbitEndpoints
import CombUnipotent.Analysis.IntegralMarkOrbitClassification

/-! # The residual pencil dimension formula reduces to the two orbit formulas -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ} {A : StringFamily Q l} (H : Frame A)
    (δ : Bool) {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (C : ClassicalSpace W) (y : End ℂ W)
    (r : (∀ i, pencilResidualRow A δ i) ≃ₗ[ℂ] W)
    (n : ℕ) (a : ℂ)

/-- The residual pencil dimension formula reduces to the two orbit formulas. -/
theorem pencil_fibre_fixed
    (hs : ∀ v, C.S (r v) = r (fun i => pencilColumnSign (A.M i).space (pencilColumnLength δ i.val) (v i)))
    (hy : ∀ v, y (r v) = r (fun i => pencilStringResidual (pencilColumnLength δ i.val) (v i))) :
    finrank ℂ (C.kernelEndPiece y n a) = finrank ℂ (Q.kernelEndPiece H.X (n+2) a) + (if n = 0 ∧ δ = false then finrank ℂ (Q.kernelEndPiece H.X 0 a) else 0) := by
  have hmodel :
      finrank ℂ (C.kernelEndPiece y n a) =
        ∑ i : Fin l, if pencilColumnLength δ i.val = n + 1 then
          finrank ℂ ((A.M i).space.S.eigenspace a) else 0 := by
    exact pencil_fibre_model A (fun i : Fin l => pencilColumnLength δ i.val)
      C y r n a hs hy
  exact hmodel.trans (pencil_fibre_normalized H δ C y r n a)

end BMSZ.Theory.LeviExtension.Effective
