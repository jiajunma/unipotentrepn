import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesMassFirst

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- Choose packet representatives from the given lists. -/
theorem mass_representatives
    (f : L → HCModule S) (R : HCModule S → Ω → ℕ) (π : Ω → L)
    (ho : Function.Surjective π)
    (hl : ∀ i, ∃ l, Series (f i) l ∧ (∀ Y ∈ l, Member I Z χ Y) ∧ ∀ x, ((l).map (fun Y => R Y x)).sum = R (f i) x)
    (hr : ∀ i x, R (f i) x = (if π x = i then 1 else 0)) :
    ∃ g : L → HCModule S, (∀ i, Member I Z χ (g i)) ∧ ∀ i x, R (g i) x ≤ (if π x = i then 1 else 0) := by
  have hpoint : ∀ i : L, ∃ Y, Member I Z χ Y ∧ ∀ x, R Y x ≤ (if π x = i then 1 else 0) := by
    intro i
    obtain ⟨l, hseries, ht, hs⟩ := hl i
    exact mass_first R π ho i ht (fun x => (hs x).trans (hr i x))
  choose g hg using hpoint
  exact ⟨g, fun i => (hg i).1, fun i x => (hg i).2 x⟩

end BMSZ.Counting.Continuation.AV.Packet
