import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.Foundations
import CombUnipotent.Annihilator.StrictVariety
import CombUnipotent.Annihilator.SeriesClosureFactors

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}
open BMSZ.Theory BMSZ.Theory.TypeAPacket
variable {ψ : Character D.U} {J : TwoSidedIdeal D.U}

/-- Each constituent variety lies in the parent variety. -/
theorem packet_factor_variety (t : Series X l)
    (hs : ∀ z : Z, ∀ v, X.action z.val v = χ z • v)
    (hy : Y ∈ l) :
    D.pbw.variety Y.M.ann ⊆ D.pbw.variety X.M.ann := by
  exact D.pbw.antitone (packet_factors t hs Y hy).2.1

end BMSZ.Counting.Continuation.AV.Packet
