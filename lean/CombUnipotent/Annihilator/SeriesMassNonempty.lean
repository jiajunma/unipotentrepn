import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesMassEmpty

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- An indicator with a nonempty fibre forces a nonempty factor list. -/
theorem mass_nonempty (R : HCModule S → Ω → ℕ) (π : Ω → L)
    (ho : Function.Surjective π) (i : L) (l : List (HCModule S))
    (h : ∀ x, ((l).map (fun Y => R Y x)).sum = (if π x = i then 1 else 0)) :
    l ≠ [] := by
  intro hl
  obtain ⟨x, hx⟩ := ho i
  have h' := h x
  rw [hl, mass_empty R x, if_pos hx] at h'
  simp at h'

end BMSZ.Counting.Continuation.AV.Packet
