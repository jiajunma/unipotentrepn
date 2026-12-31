import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.Foundations
import CombUnipotent.Annihilator.StrictVariety

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}
open BMSZ.Theory BMSZ.Theory.TypeAPacket
variable {ψ : Character D.U} {J : TwoSidedIdeal D.U}

/-- The annihilator is prime using the full group action. -/
theorem packet_prime (hx : X.Simple) (ho : Over ψ X.M.ann) :
    MixedBound.Prime X.M.ann := by exact BMSZ.Counting.Continuation.AV.prime (BMSZ.Counting.Continuation.AV.hcPrimitive S X hx ψ ho)

end BMSZ.Counting.Continuation.AV.Packet
