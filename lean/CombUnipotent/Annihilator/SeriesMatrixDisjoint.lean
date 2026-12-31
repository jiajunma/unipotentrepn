import CombUnipotent.Annihilator.SeriesSpanForms
import CombUnipotent.Annihilator.SeriesMatrixTransport
import CombUnipotent.Annihilator.SeriesMatrixRowOnce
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

/-- Singleton series for independent columns distinguish the actual pairs. -/
theorem matrix_disjoint (M : RealLabels S Γ)
    (f : L → HCModule S)
    (ks : L → List Γ)
    (hi : LinearIndependent ℂ (fun i ↦ classOf (ks i)))
    (hl : ∀ i, PairSeries (f i) M.obj ⊤ (ks i))
    (h : ∀ i, ∃ a, ks i = [a]) :
    ∀ i j, (f i).Equivalent (f j) → i = j := by
  intro i j he
  obtain ⟨a, ha'⟩ := h i
  obtain ⟨b, hb'⟩ := h j
  have ha : a ∈ ks i := by simp [ha']
  have hb : b ∈ ks j := by simp [hb']
  have hab : a = b := matrix_transport M f ks hl h i j a b ha hb he
  apply matrix_row_once ks hi h i j a ha
  rw [hab]
  exact hb

end BMSZ.Counting.Continuation.AV.Packet
