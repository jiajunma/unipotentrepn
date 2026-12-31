import CombUnipotent.Annihilator.SeriesSpanForms
import CombUnipotent.Annihilator.SeriesSpanSimple

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {Γ L Ω : Type}

/-- A test counts every occurrence. -/
theorem span_evaluate (u : Γ → ℕ) (l : List Γ) : rowTest u (classOf l) = ((l.map u).sum : ℂ) := by
  induction l with
  | nil =>
      simp [classOf]
  | cons a l ih =>
      simp only [classOf, List.map_cons, List.sum_cons] at ih ⊢
      rw [map_add, span_simple, ih, Nat.cast_add]

end BMSZ.Counting.Continuation.AV.Packet
