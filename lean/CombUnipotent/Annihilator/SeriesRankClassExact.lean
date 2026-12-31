import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesPairRefl
import CombUnipotent.Annihilator.SeriesPairTrans
import CombUnipotent.Annihilator.SeriesPairSymm

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- Equality of classes gives a full compact pair equivalence. -/
theorem count_class_exact (hx : Member I Z χ X) (hy : Member I Z χ Y)
    (h : toClass I Z χ X hx = toClass I Z χ Y hy) : HCModule.Equivalent X Y := by
  have hP : (Quot.lift (fun T : {M : HCModule S // Member I Z χ M} => HCModule.Equivalent X T.val)
      (fun a b hab => propext ⟨fun e => series_trans e hab, fun e => series_trans e (series_symm hab)⟩))
      (toClass I Z χ X hx) := series_refl X
  rw [h] at hP
  exact hP

end BMSZ.Counting.Continuation.AV.Packet
