import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesLayerImages
import CombUnipotent.Annihilator.SeriesMassFirst
import CombUnipotent.Annihilator.Blocks
import CombUnipotent.Annihilator.Foundations

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}
open BMSZ.Theory.TypeAPacket
variable {Γ : Type} {T : Γ → HCModule S} {k : List Γ} {j : Γ}
    {W W' : Submodule ℂ X.M.V} {ψ : Character D.U}

/-- The simultaneous constituents supply separated support representatives. -/
theorem layer_representatives (f : L → HCModule S)
    (R : HCModule S → Ω → ℕ) (π : Ω → L)
    (ho : Function.Surjective π)
    (hl : ∀ i, ∃ k : List Γ, PairSeries (f i) T ⊤ k ∧ (∀ a ∈ k, Member I Z χ (T a)) ∧ (∀ x, ((k.map T).map (fun Y => R Y x)).sum = R (f i) x))
    (hr : ∀ i x, R (f i) x = (if π x = i then 1 else 0)) :
    ∃ g : L → HCModule S, (∀ i, Member I Z χ (g i)) ∧ ∀ i x, R (g i) x ≤ (if π x = i then 1 else 0) := by
  have h : ∀ i, ∃ Y, Member I Z χ Y ∧ ∀ x, R Y x ≤ (if π x = i then 1 else 0) := by
    intro i
    obtain ⟨k, ht, hmem, hs⟩ := hl i
    exact mass_first (l := k.map T) R π ho i (layer_images hmem)
      (fun x => (hs x).trans (hr i x))
  choose g hg using h
  exact ⟨g, fun i => (hg i).1, fun i => (hg i).2⟩

end BMSZ.Counting.Continuation.AV.Packet
