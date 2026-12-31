import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.Foundations
import CombUnipotent.Annihilator.StrictVariety
import CombUnipotent.Annihilator.SeriesClosureInherit

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}
open BMSZ.Theory BMSZ.Theory.TypeAPacket
variable {ψ : Character D.U} {J : TwoSidedIdeal D.U}

/-- Every proper ideal with the character sits in a coatom with that character. -/
theorem packet_extend (hz : Over ψ I) (h : I ≠ ⊤) :
    ∃ J : TwoSidedIdeal D.U, I ≤ J ∧ IsCoatom J ∧ Over ψ J := by
  obtain ⟨J', hIJ, hJ⟩ := BMSZ.Theory.Central.extend h
  exact ⟨J', hIJ, hJ, packet_inherit hz hIJ⟩

end BMSZ.Counting.Continuation.AV.Packet
