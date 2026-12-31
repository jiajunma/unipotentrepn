import CombUnipotent.Annihilator.SeriesSpanForms

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {Γ L Ω : Type}

/-- Different columns have different lists. -/
theorem matrix_distinct (ks : L → List Γ)
    (hi : LinearIndependent ℂ (fun i ↦ classOf (ks i)))
    (i j : L) (he : ks i = ks j) : i = j := by
  exact hi.injective (congrArg classOf he)

end BMSZ.Counting.Continuation.AV.Packet
