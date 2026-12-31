import CombUnipotent.Annihilator.SeriesReductionData
import CombUnipotent.Annihilator.Scalar
import CombUnipotent.Annihilator.WallFibreFinite
import CombUnipotent.Annihilator.PacketBound
import CombUnipotent.Annihilator.SeriesReductionPerm
import CombUnipotent.Annihilator.SeriesReductionFiltration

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
open RealProducts
variable {B : Flag D} {R₀ : B.Roots} {Q₀ : R₀.Lattice} {n : ℕ}

/-- Occurrence in an arbitrary filtration is equivalent to membership in the chosen one. -/
theorem reduction_occurs (M : RealLabels S Γ) (hf : FiniteReal M) (X : HCModule S) (a : Γ) :
    reductionOccurs M X a ↔ a ∈ reductionList M hf X := by
  constructor
  · rintro ⟨k, p, ha⟩
    exact (reduction_perm M hf p).mem_iff.mpr ha
  · intro ha
    exact ⟨reductionList M hf X, reduction_filtration M hf X, ha⟩

end BMSZ.Counting.Continuation.AV.Packet
