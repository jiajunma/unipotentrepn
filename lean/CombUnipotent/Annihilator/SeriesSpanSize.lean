import CombUnipotent.Annihilator.SeriesSpanForms

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {Γ L Ω : Type}

/-- The size of a sector is the dimension in the simple basis. -/
theorem span_size (s : Set Γ) : finrank ℂ (basal (irrBasis Γ) s) = Nat.card s := by
  exact Module.finrank_eq_nat_card_basis (basalBasis (irrBasis Γ) s (basal (irrBasis Γ) s) rfl)

end BMSZ.Counting.Continuation.AV.Packet
