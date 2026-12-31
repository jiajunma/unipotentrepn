import CombUnipotent.Annihilator.SeriesSpanForms
import CombUnipotent.Annihilator.SeriesSpanBasal
import CombUnipotent.Annihilator.SeriesSpanInside
import CombUnipotent.Annihilator.SeriesSpanSize
import CombUnipotent.Annihilator.SeriesSpanDimension

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {Γ L Ω : Type}

/-- Independent columns fill the entire bounded sector. -/
theorem span_full (ks : L → List Γ)
    (s : Set Γ)
    [Finite L] [Finite s]
    (hk : ∀ i a, a ∈ ks i → a ∈ s)
    (hi : LinearIndependent ℂ (fun i ↦ classOf (ks i)))
    (hc : Nat.card s ≤ Nat.card L) :
    columnSpan ks = basal (irrBasis Γ) s := by
  letI : FiniteDimensional ℂ (basal (irrBasis Γ) s) := span_basal s
  apply Submodule.eq_of_le_of_finrank_le (span_inside ks s hk)
  rw [span_size s, span_dimension ks hi]
  exact hc

end BMSZ.Counting.Continuation.AV.Packet
