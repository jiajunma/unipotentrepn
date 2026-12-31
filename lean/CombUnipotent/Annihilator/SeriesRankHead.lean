import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesPairHead

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- The first simple quotient is bounded by the rank of its source. -/
theorem count_head
    (R : HCModule S → Ω → ℕ)
    (ha : ∀ U X Y : HCModule S, Short U X Y → Y.Simple → ∀ x, R Y x + R U x = R X x)
    (t : Series X (Y :: l)) :
    ∀ x, R Y x ≤ R X x := by
  intro x
  obtain ⟨hY, U, hU, _⟩ := series_head t
  rw [← ha U X Y hU hY x]
  exact Nat.le_add_right _ _

end BMSZ.Counting.Continuation.AV.Packet
