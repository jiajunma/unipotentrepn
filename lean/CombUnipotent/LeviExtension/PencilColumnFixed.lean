import CombUnipotent.LeviExtension.PencilStringRealization
import CombUnipotent.LeviExtension.PencilColumnSign

/-! # The swapped induction coordinate satisfies the symmetry from hs -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open BMSZ.Orbit.OrthogonalFamily
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Q : ClassicalSpace V) (A : End ℂ V) (f : (ℂ × ℂ) ≃ₗ[ℂ] V)

/-- The swapped induction coordinate satisfies the symmetry from hs. -/
theorem pencil_column_fixed (Q : ClassicalSpace V) (f : (ℂ × ℂ) ≃ₗ[ℂ] V)
    (hs : ∀ a b : ℂ, Q.S (f (a, b)) = f (b, a)) :
    ∀ a b : ℂ, Q.S (((LinearEquiv.prodComm ℂ ℂ ℂ).trans f) (a, b)) =
      ((LinearEquiv.prodComm ℂ ℂ ℂ).trans f) (b, a) := by
  intro a b
  exact hs b a

end BMSZ.Theory.LeviExtension.Effective
