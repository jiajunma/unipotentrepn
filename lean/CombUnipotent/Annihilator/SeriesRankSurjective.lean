import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesRankRepresentative
import CombUnipotent.Annihilator.SeriesRankExhaust
import CombUnipotent.Annihilator.SeriesRankClassSound

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- The saturated list gives all classes. -/
theorem count_surjective [Finite L] (f : L → HCModule S)
    (hm : ∀ i, Member I Z χ (f i))
    (hf : ∀ i j, HCModule.Equivalent (f i) (f j) → i = j)
    (h : ListBound I Z χ (Nat.card L)) :
    Function.Surjective (fun i => toClass I Z χ (f i) (hm i)) := by
  intro c
  obtain ⟨X, hx, hX⟩ := count_representative (I := I) (Z := Z) (χ := χ) c
  obtain ⟨i, hi⟩ := count_exhaust (I := I) (Z := Z) (χ := χ) f hm hf h X hx
  refine ⟨i, ?_⟩
  exact (count_class_sound (I := I) (Z := Z) (χ := χ) (hm i) hx hi).trans hX

end BMSZ.Counting.Continuation.AV.Packet
