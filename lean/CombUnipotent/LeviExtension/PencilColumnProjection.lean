import CombUnipotent.LeviExtension.PencilColumnSign
import CombUnipotent.LeviExtension.PencilStringRealization

/-! # Project away the two empty-index function factors -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Project away the two empty-index function factors. -/
theorem pencil_column_projection : ∃ F : (((Fin 0 → ℂ) × (Fin 0 → ℂ)) × (Fin 1 → V)) ≃ₗ[ℂ] (Fin 1 → V), ∀ a b w, F ((a, b), w) = w := by
  refine ⟨{
    toFun := fun x => x.2
    invFun := fun w => ((0, 0), w)
    left_inv := by
      rintro ⟨⟨a, b⟩, w⟩
      apply Prod.ext
      · apply Prod.ext
        · exact funext fun i => Fin.elim0 i
        · exact funext fun i => Fin.elim0 i
      · rfl
    right_inv := by
      intro w
      rfl
    map_add' := by
      intro x y
      rfl
    map_smul' := by
      intro c x
      rfl
  }, ?_⟩
  intro a b w
  rfl

end BMSZ.Theory.LeviExtension.Effective
