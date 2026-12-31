import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.Foundations
import CombUnipotent.Annihilator.StrictVariety
import CombUnipotent.Annihilator.SeriesPairConstituents

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}
open BMSZ.Theory BMSZ.Theory.TypeAPacket
variable {ψ : Character D.U} {J : TwoSidedIdeal D.U}

/-- Every constituent respects the ideal that actually kills the parent and the same sector. -/
theorem packet_factors (t : Series X l)
    (hs : ∀ z : Z, ∀ v, X.action z.val v = χ z • v) :
    ∀ Y ∈ l, Member X.M.ann Z χ Y := by
  exact series_constituents t ⟨le_rfl, hs⟩

end BMSZ.Counting.Continuation.AV.Packet
