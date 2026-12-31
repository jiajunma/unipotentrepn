import CombUnipotent.LeviExtension.PencilSeriesEntry
import CombUnipotent.Orbit.Eigenflag.PencilHull

/-! # Zero evaluation commutes with renaming to none -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module MvPolynomial BMSZ.Orbit.Eigenflag

variable {E α : Type} [AddCommGroup E] [Module ℂ E] [Finite α]
    (e : E ≃ₗ[ℂ] (Option α → ℂ))

/-- Zero evaluation commutes with renaming to none. -/
theorem pencil_series_zero (p : MvPolynomial Unit ℂ) : aeval (0 : Option α → ℂ) (MvPolynomial.rename (fun _ : Unit ↦ (none : Option α)) p) = aeval (0 : Unit → ℂ) p := by
  rw [aeval_rename]
  exact congrArg (fun v : Unit → ℂ => aeval v p) (by funext u; rfl)

end BMSZ.Theory.LeviExtension.Effective
