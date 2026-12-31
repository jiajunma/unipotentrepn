import CombUnipotent.Annihilator.SeriesSpanForms

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {Γ L Ω : Type}

/-- The selected group retains every occurrence in one of its columns. -/
theorem span_keep (ks : L → List Γ) (r : L → Ω → ℕ) (i j : L) (u : Γ → ℕ) (hji : r j = r i) (a : Γ) (ha : a ∈ ks j) : rowPart ks r i u a = u a := by
  unfold rowPart
  exact if_pos ⟨j, ha, hji⟩

end BMSZ.Counting.Continuation.AV.Packet
