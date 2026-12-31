import CombUnipotent.Annihilator.SeriesSpanForms
import CombUnipotent.Annihilator.SeriesSpanGenerators

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {Γ L Ω : Type}

/-- Equal total ranks give equality on the column span. -/
theorem span_agreement (ks : L → List Γ) (u v : Γ → ℕ)
    (he : ∀ i, ((ks i).map u).sum = ((ks i).map v).sum)
    (x : KGroup Γ) (hx : x ∈ columnSpan ks) :
    rowTest u x = rowTest v x := by
  exact LinearMap.eqOn_span (span_generators ks u v he) (by simpa [columnSpan] using hx)

end BMSZ.Counting.Continuation.AV.Packet
