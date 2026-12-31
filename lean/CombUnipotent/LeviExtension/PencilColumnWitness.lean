import CombUnipotent.LeviExtension.PencilStringRealization
import CombUnipotent.LeviExtension.PencilColumnSign

/-! # The relation at (1,0) forces A to be nonzero -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open BMSZ.Orbit.OrthogonalFamily
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Q : ClassicalSpace V) (A : End ℂ V) (f : (ℂ × ℂ) ≃ₗ[ℂ] V)

/-- The relation at (1,0) forces A to be nonzero. -/
theorem pencil_column_witness (A : End ℂ V) (f : (ℂ × ℂ) ≃ₗ[ℂ] V) (ha : ∀ a b : ℂ, A (f (a, b)) = f (a, -b)) : A ≠ 0 := by
  intro hA
  have h₁ : A (f (1, 0)) = f (1, 0) := by
    simpa using ha 1 0
  have hf : f (1, 0) = (0 : V) := by
    calc
      f (1, 0) = A (f (1, 0)) := h₁.symm
      _ = (0 : End ℂ V) (f (1, 0)) := by rw [hA]
      _ = 0 := by simp
  have hf' : f (0, 0) = (0 : V) := by
    simp
  have hpair : ((1, 0) : ℂ × ℂ) = (0, 0) :=
    f.injective (hf.trans hf'.symm)
  have hone : (1 : ℂ) = 0 := congrArg Prod.fst hpair
  exact (one_ne_zero : (1 : ℂ) ≠ 0) hone

end BMSZ.Theory.LeviExtension.Effective
