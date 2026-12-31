import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesRankClassExact

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- The separated list maps injectively to the classes. -/
theorem count_injective (f : L → HCModule S) (hm : ∀ i, Member I Z χ (f i))
    (hf : ∀ i j, HCModule.Equivalent (f i) (f j) → i = j) :
    Function.Injective (fun i => toClass I Z χ (f i) (hm i)) := by
  intro i j h
  exact hf i j (count_class_exact (I := I) (Z := Z) (χ := χ) (hm i) (hm j) h)

end BMSZ.Counting.Continuation.AV.Packet
