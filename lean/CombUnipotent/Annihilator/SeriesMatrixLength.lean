import CombUnipotent.Annihilator.SeriesSpanForms

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {Γ L Ω : Type}

/-- A list of unit contributions has total equal to its length. -/
theorem matrix_length (l : List Γ) (u : Γ → ℕ) (h : ∀ a ∈ l, u a = 1) :
    (l.map u).sum = l.length := by
  revert h
  induction l with
  | nil =>
      intro h
      simp
  | cons a l ih =>
      intro h
      have ha : u a = 1 := h a (by simp)
      have hl : ∀ b ∈ l, u b = 1 := by
        intro b hb
        exact h b (by simp [hb])
      simp [ha, ih hl, Nat.add_comm]

end BMSZ.Counting.Continuation.AV.Packet
