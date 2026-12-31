import CombUnipotent.Annihilator.SeriesSpanForms

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {Γ L Ω : Type}

/-- Every part is bounded by the sum. -/
theorem span_bound (u : Γ → ℕ) (l : List Γ) (a : Γ) (ha : a ∈ l) :
    u a ≤ (l.map u).sum := by
  revert ha
  induction l with
  | nil =>
      intro h
      simp at h
  | cons b l ih =>
      intro h
      simp only [List.map_cons, List.sum_cons]
      rw [List.mem_cons] at h
      rcases h with h | h
      · subst a
        exact Nat.le_add_right _ _
      · exact (ih h).trans (Nat.le_add_left _ _)

end BMSZ.Counting.Continuation.AV.Packet
