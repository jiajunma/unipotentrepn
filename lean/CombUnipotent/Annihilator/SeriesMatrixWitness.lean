import CombUnipotent.Annihilator.SeriesSpanForms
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

/-- Detection of every occurring row from the sector hypothesis. -/
theorem matrix_witness
    (M : RealLabels S Γ)
    (ks : L → List Γ)
    (hk : ∀ i a, a ∈ ks i → InBlock I Z χ (M.obj a))
    (R : HCModule S → Ω → ℕ)
    (hp : ∀ V : HCModule S, Member I Z χ V → ∃ x, 0 < R V x) :
    ∀ i a, a ∈ ks i → ∃ x, 0 < R (M.obj a) x := by
  intro i a ha
  exact hp (M.obj a) ⟨M.simple a, hk i a ha⟩

end BMSZ.Counting.Continuation.AV.Packet
