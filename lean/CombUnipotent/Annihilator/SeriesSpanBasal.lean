import CombUnipotent.Annihilator.SeriesSpanForms

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {Γ L Ω : Type}

/-- Finite dimensionality on a finite sector. -/
theorem span_basal (s : Set Γ) [Finite s] : FiniteDimensional ℂ (basal (irrBasis Γ) s) := by
  exact Module.Finite.of_basis (basalBasis (irrBasis Γ) s (basal (irrBasis Γ) s) rfl)

end BMSZ.Counting.Continuation.AV.Packet
