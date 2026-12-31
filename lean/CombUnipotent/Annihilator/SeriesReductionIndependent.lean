import CombUnipotent.Annihilator.SeriesReductionData
import CombUnipotent.Annihilator.Scalar
import CombUnipotent.Annihilator.WallFibreFinite
import CombUnipotent.Annihilator.PacketBound
import CombUnipotent.Annihilator.SeriesReductionClass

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

/-- Independence of the pair classes is independent of the filtration choices. -/
theorem reduction_independent
    (M : RealLabels S Γ)
    (hf : FiniteReal M)
    (f : L → HCModule S)
    (hi : LinearIndependent ℂ (fun i ↦ reductionColumn M hf (f i)))
    (ks : L → List Γ)
    (hl : ∀ i, PairSeries (f i) M.obj ⊤ (ks i)) :
    LinearIndependent ℂ (fun i ↦ classOf (ks i)) := by
  have h : (fun i ↦ reductionColumn M hf (f i)) = fun i ↦ classOf (ks i) := by
    funext i
    exact reduction_class M hf (hl i)
  rw [← h]
  exact hi

end BMSZ.Counting.Continuation.AV.Packet
