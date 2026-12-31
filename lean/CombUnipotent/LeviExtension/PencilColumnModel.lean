import CombUnipotent.LeviExtension.PencilColumnTest
import CombUnipotent.LeviExtension.PencilColumnImage
import CombUnipotent.LeviExtension.PencilStringRealization

/-! # The evaluation map is a linear equivalence -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open BMSZ.Orbit.OrthogonalFamily
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Q : ClassicalSpace V) (A : End ℂ V) (f : (ℂ × ℂ) ≃ₗ[ℂ] V)

/-- The evaluation map is a linear equivalence. -/
theorem pencil_column_model (f : (ℂ × ℂ) ≃ₗ[ℂ] V) :
    ∃ F : (((Fin 1 → ℂ) × (Fin 1 → ℂ)) × (Fin 0 → V)) ≃ₗ[ℂ] (Fin 1 → V),
      ∀ a b w (j : Fin 1), F ((a, b), w) j = f (a 0, b 0) := by
  let T : (((Fin 1 → ℂ) × (Fin 1 → ℂ)) × (Fin 0 → V)) →ₗ[ℂ] (Fin 1 → V) :=
    { toFun := fun x => fun _ => f (x.1.1 0, x.1.2 0)
      map_add' := by
        intro x y
        funext j
        exact map_add f (x.1.1 0, x.1.2 0) (y.1.1 0, y.1.2 0)
      map_smul' := by
        intro c x
        funext j
        exact map_smul f c (x.1.1 0, x.1.2 0) }
  have hT : Function.Bijective T := by
    constructor
    · simpa [T] using (pencil_column_test f)
    · simpa [T] using (pencil_column_image f)
  refine ⟨LinearEquiv.ofBijective T hT, ?_⟩
  intro a b w j
  rfl

end BMSZ.Theory.LeviExtension.Effective
