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

/-- Only uniqueness at the specified central character is needed. -/
theorem packet_duflo (u : Duflo D.U) (ψ : Character D.U) :
    ∀ J : TwoSidedIdeal D.U, IsCoatom J → Over ψ J → J = maximal u ψ := by
  intro J hJ hOver
  exact (u ψ).unique ⟨hJ, hOver⟩ (maximal_spec u ψ)

end BMSZ.Counting.Continuation.AV.Packet
