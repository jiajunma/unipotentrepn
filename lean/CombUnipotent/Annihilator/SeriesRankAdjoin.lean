import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesPairSymm

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- Adjoining a missing class gives a separated family with one more element. -/
theorem count_adjoin (f : L → HCModule S)
    (hf : ∀ i j, HCModule.Equivalent (f i) (f j) → i = j)
    (X : HCModule S) (hx : ∀ i, ¬ HCModule.Equivalent (f i) X) :
    ∀ i j : Option L, HCModule.Equivalent (i.elim X f) (j.elim X f) → i = j := by
  intro i j h
  cases i with
  | none =>
      cases j with
      | none => rfl
      | some j =>
          change HCModule.Equivalent X (f j) at h
          exact (hx j (series_symm h)).elim
  | some i =>
      cases j with
      | none =>
          change HCModule.Equivalent (f i) X at h
          exact (hx i h).elim
      | some j =>
          change HCModule.Equivalent (f i) (f j) at h
          exact congrArg Option.some (hf i j h)

end BMSZ.Counting.Continuation.AV.Packet
