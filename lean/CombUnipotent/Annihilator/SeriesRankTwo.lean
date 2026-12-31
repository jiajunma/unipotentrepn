import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesRankHead
import CombUnipotent.Annihilator.SeriesPairHead

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- The sum of the first two constituents is bounded by the ambient rank. -/
theorem count_two (R : HCModule S → Ω → ℕ)
    (ha : ∀ U X Y : HCModule S, Short U X Y → Y.Simple → ∀ x, R Y x + R U x = R X x)
    (t : Series X (Y :: V :: l)) : ∀ x, R Y x + R V x ≤ R X x := by
  intro x
  obtain ⟨hY, U', hshort, tU⟩ := series_head t
  have hle : R V x ≤ R U' x := count_head R ha tU x
  have heq : R Y x + R U' x = R X x := ha U' X Y hshort hY x
  calc
    R Y x + R V x ≤ R Y x + R U' x := Nat.add_le_add_left hle _
    _ = R X x := heq

end BMSZ.Counting.Continuation.AV.Packet
