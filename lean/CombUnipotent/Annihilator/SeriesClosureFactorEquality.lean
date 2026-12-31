import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.Foundations
import CombUnipotent.Annihilator.StrictVariety
import CombUnipotent.Annihilator.SeriesClosureFactors
import CombUnipotent.Annihilator.SeriesClosureFactorCharacter
import CombUnipotent.Annihilator.SeriesClosureFactorVariety
import CombUnipotent.Annihilator.SeriesClosureRecovery

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}
open BMSZ.Theory BMSZ.Theory.TypeAPacket
variable {ψ : Character D.U} {J : TwoSidedIdeal D.U}

/-- The annihilator of each constituent is the prescribed greatest ideal. -/
theorem packet_factor_equality (hc : IsCoatom I)
    (hu : ∀ J : TwoSidedIdeal D.U, IsCoatom J → Over ψ J → J = I)
    (ho : Over ψ X.M.ann)
    (hs : ∀ z : Z, ∀ v, X.action z.val v = χ z • v)
    (hv : D.pbw.variety X.M.ann ⊆ D.pbw.variety I)
    (t : Series X l)
    (hy : Y ∈ l) :
    Y.M.ann = I := by
  exact packet_recovery hc hu (packet_factors t hs Y hy).1
    (packet_factor_character t ho hs hy)
    (Set.Subset.trans (packet_factor_variety t hs hy) hv)

end BMSZ.Counting.Continuation.AV.Packet
