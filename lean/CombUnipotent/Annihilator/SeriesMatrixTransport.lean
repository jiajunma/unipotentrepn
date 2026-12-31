import CombUnipotent.Annihilator.SeriesSpanForms
import CombUnipotent.Annihilator.SeriesMatrixFactor
import CombUnipotent.Annihilator.SeriesPairTrans
import CombUnipotent.Annihilator.SeriesPairSymm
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

/-- Isomorphic columns have identical simple labels. -/
theorem matrix_transport
    (M : RealLabels S Γ)
    (f : L → HCModule S)
    (ks : L → List Γ)
    (hl : ∀ i, PairSeries (f i) M.obj ⊤ (ks i))
    (h : ∀ i, ∃ a, ks i = [a])
    (i j : L)
    (a b : Γ) (ha : a ∈ ks i) (hb : b ∈ ks j)
    (he : HCModule.Equivalent (f i) (f j)) : a = b := by
  exact M.distinct a b (series_trans (series_trans (series_symm (matrix_factor M f ks hl h i a ha)) he) (matrix_factor M f ks hl h j b hb))

end BMSZ.Counting.Continuation.AV.Packet
