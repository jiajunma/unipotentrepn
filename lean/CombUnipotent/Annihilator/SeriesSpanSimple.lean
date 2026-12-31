import CombUnipotent.Annihilator.SeriesSpanForms

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {Γ L Ω : Type}

/-- A rank test on a simple class. -/
theorem span_simple (u : Γ → ℕ) (a : Γ) : rowTest u (irrBasis Γ a) = (u a : ℂ) := by
  unfold rowTest
  exact Basis.constr_basis (irrBasis Γ) ℂ (fun a ↦ (u a : ℂ)) a

end BMSZ.Counting.Continuation.AV.Packet
