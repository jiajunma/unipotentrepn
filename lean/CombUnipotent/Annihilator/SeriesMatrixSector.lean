import CombUnipotent.Annihilator.SeriesSpanForms
import CombUnipotent.Annihilator.SeriesMatrixFactor
import CombUnipotent.Annihilator.SeriesPairMember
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

/-- All columns are simple and satisfy both sector conditions. -/
theorem matrix_sector
    (M : RealLabels S Γ)
    (f : L → HCModule S)
    (ks : L → List Γ)
    (hk : ∀ i a, a ∈ ks i → InBlock I Z χ (M.obj a))
    (hl : ∀ i, PairSeries (f i) M.obj ⊤ (ks i))
    (h : ∀ i, ∃ a, ks i = [a]) :
    ∀ i, Member I Z χ (f i) := by
  intro i
  obtain ⟨a, ha⟩ := h i
  have ha' : a ∈ ks i := by rw [ha]; simp
  exact series_member (I := I) (Z := Z) (χ := χ) (matrix_factor M f ks hl h i a ha') ⟨M.simple a, hk i a ha'⟩

end BMSZ.Counting.Continuation.AV.Packet
