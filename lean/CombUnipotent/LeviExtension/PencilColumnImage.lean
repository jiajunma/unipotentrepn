import CombUnipotent.LeviExtension.PencilStringRealization

/-! # Constant witnesses give surjectivity of the pencil column map -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open BMSZ.Orbit.OrthogonalFamily
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Q : ClassicalSpace V) (A : End ℂ V) (f : (ℂ × ℂ) ≃ₗ[ℂ] V)

/-- Constant witnesses give surjectivity of the pencil column map. -/
theorem pencil_column_image : Function.Surjective (fun x : (((Fin 1 → ℂ) × (Fin 1 → ℂ)) × (Fin 0 → V)) => fun _ : Fin 1 => f (x.1.1 0, x.1.2 0)) := by
  intro v
  refine ⟨((fun _ => (f.symm (v 0)).1, fun _ => (f.symm (v 0)).2), fun _ => (0 : V)), ?_⟩
  funext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst i
  exact LinearEquiv.apply_symm_apply f (v 0)

end BMSZ.Theory.LeviExtension.Effective
