import CombUnipotent.Orbit.Eigenflag.PencilHull

/-! # Evaluate the single-variable pullback through the scalar chart -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module MvPolynomial BMSZ.Orbit.Eigenflag

variable {E α : Type} [AddCommGroup E] [Module ℂ E] [Finite α]
    (e : E ≃ₗ[ℂ] (Option α → ℂ))

/-- Evaluate the single-variable pullback through the scalar chart -/
theorem pencil_series_entry (p : MvPolynomial Unit ℂ) (z : Option α → ℂ) :
    aeval z (MvPolynomial.rename (fun _ : Unit ↦ (none : Option α)) p) =
      aeval ((LinearEquiv.funUnique Unit ℂ ℂ).symm (z none)) p := by
  rw [aeval_rename]
  have h : z ∘ (fun _ : Unit ↦ (none : Option α)) =
      (LinearEquiv.funUnique Unit ℂ ℂ).symm (z none) := by
    funext u
    cases u
    rfl
  rw [h]

end BMSZ.Theory.LeviExtension.Effective
