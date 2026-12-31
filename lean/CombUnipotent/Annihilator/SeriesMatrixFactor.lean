import CombUnipotent.Annihilator.SeriesSpanForms
import CombUnipotent.Annihilator.SeriesLayerSingleton
import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.Blocks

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

/-- An occurrence in a singleton series represents the whole pair. -/
theorem matrix_factor (M : RealLabels S Γ) (f : L → HCModule S) (ks : L → List Γ)
    (hl : ∀ i, PairSeries (f i) M.obj ⊤ (ks i)) (h : ∀ i, ∃ a, ks i = [a]) :
    ∀ i a, a ∈ ks i → HCModule.Equivalent (f i) (M.obj a) := by
  intro i a ha
  obtain ⟨b, hb⟩ := h i
  rw [hb] at ha
  have hab : a = b := List.mem_singleton.mp ha
  subst a
  apply layer_singleton
  rw [← hb]
  exact hl i

end BMSZ.Counting.Continuation.AV.Packet
