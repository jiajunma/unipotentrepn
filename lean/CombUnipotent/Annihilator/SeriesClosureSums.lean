import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.Foundations
import CombUnipotent.Annihilator.StrictVariety
import CombUnipotent.Annihilator.SeriesClosureConstituents

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}
open BMSZ.Theory BMSZ.Theory.TypeAPacket
variable {ψ : Character D.U} {J : TwoSidedIdeal D.U}

/-- Every series in the given coefficient formula consists of packet members. -/
theorem packet_sums
    (f : L → HCModule S)
    (R : HCModule S → Ω → ℕ)
    (hc : IsCoatom I)
    (hu : ∀ J : TwoSidedIdeal D.U, IsCoatom J → Over ψ J → J = I)
    (ho : ∀ i, Over ψ (f i).M.ann)
    (hs : ∀ i, ∀ z : Z, ∀ v, (f i).action z.val v = χ z • v)
    (hv : ∀ i, D.pbw.variety (f i).M.ann ⊆ D.pbw.variety I)
    (hl : ∀ i, ∃ l, Series (f i) l ∧ ∀ x, ((l).map (fun Y => R Y x)).sum = R (f i) x) :
    ∀ i, ∃ l, Series (f i) l ∧ (∀ Y ∈ l, Member I Z χ Y) ∧
      ∀ x, ((l).map (fun Y => R Y x)).sum = R (f i) x := by
  intro i
  obtain ⟨l, hseries, hcoeff⟩ := hl i
  exact ⟨l, hseries, packet_constituents hc hu (ho i) (hs i) (hv i) hseries, hcoeff⟩

end BMSZ.Counting.Continuation.AV.Packet
