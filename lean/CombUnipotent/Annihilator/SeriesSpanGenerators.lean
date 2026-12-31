import CombUnipotent.Annihilator.SeriesSpanForms
import CombUnipotent.Annihilator.SeriesSpanEvaluate

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {Γ L Ω : Type}

/-- Equal total ranks give equality on the generators. -/
theorem span_generators (ks : L → List Γ) (u v : Γ → ℕ)
    (he : ∀ i, ((ks i).map u).sum = ((ks i).map v).sum) :
    Set.EqOn (rowTest u) (rowTest v) (Set.range fun i ↦ classOf (ks i)) := by
  intro x hx
  rcases hx with ⟨i, rfl⟩
  rw [span_evaluate u (ks i), span_evaluate v (ks i), he i]

end BMSZ.Counting.Continuation.AV.Packet
