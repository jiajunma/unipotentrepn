import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesMassNonempty
import CombUnipotent.Annihilator.SeriesMassHead

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- Extract a packet representative bounded by one fibre from the actual series. -/
theorem mass_first (R : HCModule S → Ω → ℕ) (π : Ω → L) (ho : Function.Surjective π) (i : L)
    (ht : ∀ Y ∈ l, Member I Z χ Y)
    (h : ∀ x, ((l).map (fun Y => R Y x)).sum = (if π x = i then 1 else 0)) :
    ∃ Y, Member I Z χ Y ∧ ∀ x, R Y x ≤ (if π x = i then 1 else 0) := by
  have hne : l ≠ [] := mass_nonempty R π ho i l h
  cases l with
  | nil => exact (hne rfl).elim
  | cons Y l' =>
      refine ⟨Y, ht Y (by simp), ?_⟩
      intro x
      exact le_trans (mass_head R Y l' x) (le_of_eq (h x))

end BMSZ.Counting.Continuation.AV.Packet
