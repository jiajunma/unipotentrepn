import CombUnipotent.Annihilator.SeriesSpanForms

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {Γ L Ω : Type}

/-- The dimension of the independent column span. -/
theorem span_dimension (ks : L → List Γ) [Finite L]
    (hi : LinearIndependent ℂ (fun i ↦ classOf (ks i))) :
    finrank ℂ (columnSpan ks) = Nat.card L := by
  letI := Fintype.ofFinite L
  rw [Nat.card_eq_fintype_card]
  unfold columnSpan
  exact finrank_span_eq_card hi

end BMSZ.Counting.Continuation.AV.Packet
