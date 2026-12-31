import CombUnipotent.LeviExtension.PencilWittEquation
import CombUnipotent.Analysis.IntegralMarkOrbitFrame

/-! # The pencil evaluates pointwise through the frame -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ} {A : StringFamily Q l} (H : Frame A)
    (Y Z : ∀ i, End ℂ (A.row i)) (z : ℂ)

/-- The pencil evaluates pointwise through the frame. -/
theorem pencil_witt_evaluation (v : A.module) :
    (H.X + z • H.e.conj (sumMap Y) + z ^ 2 • H.e.conj (sumMap Z) : End ℂ V) (H.e v) =
      H.e (sumMap (fun i => (shift i.val : End ℂ (A.row i)) + z • Y i + z ^ 2 • Z i) v) := by
  rw [pencil_witt_equation H Y Z z v]
  apply congrArg (fun w => H.e w)
  funext i
  change (shift i.val : End ℂ (A.row i)) (v i) + z • (Y i) (v i) + z ^ 2 • (Z i) (v i) =
    (shift i.val : End ℂ (A.row i)) (v i) + z • (Y i) (v i) + z ^ 2 • (Z i) (v i)
  rfl

end BMSZ.Theory.LeviExtension.Effective
