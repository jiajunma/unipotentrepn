import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesPairConstituents

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- Every later simple factor lies in the packet of the original module. -/
theorem series_kernel_member (t : Series X (Y :: l)) (hb : InBlock I Z χ X) (hu : U ∈ l) : Member I Z χ U := by exact series_constituents t hb U (List.mem_cons_of_mem Y hu)

end BMSZ.Counting.Continuation.AV.Packet
