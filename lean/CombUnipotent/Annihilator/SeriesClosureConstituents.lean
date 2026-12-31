import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.Foundations
import CombUnipotent.Annihilator.StrictVariety
import CombUnipotent.Annihilator.SeriesClosureFactors
import CombUnipotent.Annihilator.SeriesClosureFactorEquality

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}
open BMSZ.Theory BMSZ.Theory.TypeAPacket
variable {ψ : Character D.U} {J : TwoSidedIdeal D.U}

/-- The parent needs only the upper variety bound for membership of all constituents. -/
theorem packet_constituents (hc : IsCoatom I)
    (hu : ∀ J : TwoSidedIdeal D.U, IsCoatom J → Over ψ J → J = I)
    (ho : Over ψ X.M.ann)
    (hs : ∀ z : Z, ∀ v, X.action z.val v = χ z • v)
    (hv : D.pbw.variety X.M.ann ⊆ D.pbw.variety I)
    (t : Series X l) :
    ∀ Y ∈ l, Member I Z χ Y := by
  intro Y hy
  have hf := packet_factors t hs Y hy
  have hY := packet_factor_equality hc hu ho hs hv t hy
  refine ⟨hf.1, ?_, hf.2.2⟩
  rw [← hY]

end BMSZ.Counting.Continuation.AV.Packet
