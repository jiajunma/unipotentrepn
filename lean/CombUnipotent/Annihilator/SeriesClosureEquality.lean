import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.Foundations
import CombUnipotent.Annihilator.StrictVariety
import CombUnipotent.Annihilator.SeriesClosureIncluded
import CombUnipotent.Annihilator.SeriesClosurePrime

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}
open BMSZ.Theory BMSZ.Theory.TypeAPacket
variable {ψ : Character D.U} {J : TwoSidedIdeal D.U}

/-- An upper bound on the dimension forces the ideal equality. -/
theorem packet_equality (hc : IsCoatom I)
    (hu : ∀ J : TwoSidedIdeal D.U, IsCoatom J → Over ψ J → J = I)
    (hx : X.Simple)
    (ho : Over ψ X.M.ann)
    (hd : D.pbw.dimension X.M.ann ≤ D.pbw.dimension I) :
    X.M.ann = I := by
  rcases (packet_included hu hx ho).eq_or_lt with hEq | hlt
  · exact hEq
  · exfalso
    exact (not_lt_of_ge hd) (D.pbw.dimension_lt (packet_prime hx ho) hlt hc.1)

end BMSZ.Counting.Continuation.AV.Packet
