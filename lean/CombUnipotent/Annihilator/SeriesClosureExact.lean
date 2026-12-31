import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.Foundations
import CombUnipotent.Annihilator.StrictVariety
import CombUnipotent.Annihilator.SeriesClosureInherit
import CombUnipotent.Annihilator.SeriesClosureProper

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}
open BMSZ.Theory BMSZ.Theory.TypeAPacket
variable {ψ : Character D.U} {J : TwoSidedIdeal D.U}

/-- A packet member has exactly the indicated coatom as annihilator. -/
theorem packet_exact (hc : IsCoatom I) (hz : Over ψ I) (hm : Member I Z χ X) : X.M.ann = I := by
  have hO : Over ψ X.M.ann := packet_inherit hz hm.2.1
  rcases lt_or_eq_of_le hm.2.1 with hlt | heq
  · have htop : X.M.ann = ⊤ := hc.2 _ hlt
    exact (packet_proper hm.1 hO htop).elim
  · exact heq.symm

end BMSZ.Counting.Continuation.AV.Packet
