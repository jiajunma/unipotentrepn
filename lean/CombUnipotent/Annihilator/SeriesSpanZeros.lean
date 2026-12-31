import CombUnipotent.Annihilator.SeriesSpanForms

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {Γ L Ω : Type}

/-- The total of the omitted occurrences is zero. -/
theorem span_zeros (l : List Γ) : (l.map (fun _ ↦ (0 : ℕ))).sum = 0 := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

end BMSZ.Counting.Continuation.AV.Packet
