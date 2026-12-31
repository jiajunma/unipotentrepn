import CombUnipotent.LeviExtension.PencilStringResidual
import CombUnipotent.LeviExtension.PencilFibreKernel
import CombUnipotent.LeviExtension.PencilColumnSign
import CombUnipotent.Analysis.IntegralMarkOrbitEndpoints
import CombUnipotent.Analysis.IntegralMarkOrbitClassification

/-! # The push identity is the goal by definition -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ} {A : StringFamily Q l} (H : Frame A)
    (n : ℕ) (a : ℂ)

/-- The push identity is the goal by definition. -/
theorem pencil_fibre_right {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {Q : ClassicalSpace V} {l : ℕ} {A : StringFamily Q l} (H : Frame A) (n : ℕ) (a : ℂ) : ∀ v : A.module, H.X (H.e v) = H.e (fun i => pencilStringResidual (i.val+1) (v i)) := by
  intro v
  exact H.push v

end BMSZ.Theory.LeviExtension.Effective
