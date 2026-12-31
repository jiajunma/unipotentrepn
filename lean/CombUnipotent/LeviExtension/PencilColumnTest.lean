import CombUnipotent.LeviExtension.PencilStringRealization

/-! # The pencil column test is injective -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open BMSZ.Orbit.OrthogonalFamily
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Q : ClassicalSpace V) (A : End ℂ V) (f : (ℂ × ℂ) ≃ₗ[ℂ] V)

/-- The pencil column test is injective. -/
theorem pencil_column_test (f : (ℂ × ℂ) ≃ₗ[ℂ] V) : Function.Injective (fun x : (((Fin 1 → ℂ) × (Fin 1 → ℂ)) × (Fin 0 → V)) => fun _ : Fin 1 => f (x.1.1 0, x.1.2 0)) := by
  intro x y h
  have hpair : (x.1.1 0, x.1.2 0) = (y.1.1 0, y.1.2 0) :=
    f.injective (congrFun h 0)
  have h₁ : x.1.1 0 = y.1.1 0 := congrArg Prod.fst hpair
  have h₂ : x.1.2 0 = y.1.2 0 := congrArg Prod.snd hpair
  have h₃ : x.1.1 = y.1.1 := by
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    exact h₁
  have h₄ : x.1.2 = y.1.2 := by
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    exact h₂
  have h₅ : x.1 = y.1 := Prod.ext h₃ h₄
  have h₆ : x.2 = y.2 := Subsingleton.elim _ _
  exact Prod.ext h₅ h₆

end BMSZ.Theory.LeviExtension.Effective
