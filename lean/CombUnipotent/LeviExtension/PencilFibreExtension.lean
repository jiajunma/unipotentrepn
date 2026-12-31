import CombUnipotent.LeviExtension.PencilFibreRange
import CombUnipotent.LeviExtension.PencilResidualSum
import CombUnipotent.LeviExtension.PencilResidualRoot
import CombUnipotent.Analysis.IntegralMarkOrbitClassification
import CombUnipotent.LeviExtension.PencilColumnWidth

/-! # Compose the residual sum with the fibre limit and matrix formulas -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open BMSZ.ClassicalSpace.PolarOrbit BMSZ.Analysis
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ} {A : StringFamily Q l} (H : Frame A)
    (δ : Bool)

/-- Compose the residual sum with the fibre limit and matrix formulas. -/
theorem pencil_fibre_extension (h : δ = true → 0 < l) : finrank ℂ (∀ i : Fin l, pencilResidualRoot A δ i) = column H.X 1 + (if δ then 1 else 0) := by
  calc
    finrank ℂ (∀ i : Fin l, pencilResidualRoot A δ i) =
        ∑ i : Fin l, pencilColumnWidth δ i.val (finrank ℂ (A.M i).V) :=
      pencil_residual_sum A δ
    _ = (∑ i : Fin l, if 1 < i.val + 1 then finrank ℂ (A.M i).V else 0) +
          (if δ then 1 else 0) :=
      pencil_fibre_limit (fun i : Fin l => finrank ℂ (A.M i).V) δ h
    _ = column H.X 1 + (if δ then 1 else 0) := by
      rw [pencil_fibre_matrix H 1]

end BMSZ.Theory.LeviExtension.Effective
