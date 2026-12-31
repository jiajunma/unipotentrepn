import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.Foundations
import CombUnipotent.Annihilator.StrictVariety
import CombUnipotent.Annihilator.SeriesClosureInherit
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

/-- The central kernel passes to every simple constituent. -/
theorem packet_factor_character (t : Series X l)
    (ho : Over ψ X.M.ann)
    (hs : ∀ z : Z, ∀ v, X.action z.val v = χ z • v)
    (hy : Y ∈ l) :
    Over ψ Y.M.ann := by exact packet_inherit ho (packet_factors t hs Y hy).2.1

end BMSZ.Counting.Continuation.AV.Packet
