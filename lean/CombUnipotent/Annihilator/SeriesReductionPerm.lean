import CombUnipotent.Annihilator.SeriesReductionData
import CombUnipotent.Annihilator.Scalar
import CombUnipotent.Annihilator.WallFibreFinite
import CombUnipotent.Annihilator.PacketBound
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

/-- The choice of filtration changes the list only by a permutation. -/
theorem reduction_perm (M : RealLabels S Γ) (hf : FiniteReal M)
    (p : PairSeries X M.obj ⊤ k) :
    (reductionList M hf X).Perm k := by
  exact hf.2.1 X _ _ (reduction_filtration M hf X) p

end BMSZ.Counting.Continuation.AV.Packet
