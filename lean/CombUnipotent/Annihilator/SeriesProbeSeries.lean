import CombUnipotent.Annihilator.SeriesReductionData
import CombUnipotent.Annihilator.SeriesProbeRows
import CombUnipotent.Annihilator.WallFibreFinite
import CombUnipotent.Annihilator.PacketBound
import CombUnipotent.Annihilator.Scalar
import CombUnipotent.Annihilator.SeriesProbeSum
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
variable {ι κ τ Δ β : Type} [Fintype ι] [DecidableEq ι]

/-- Compute any test from any filtration. -/
theorem probe_series (M : RealLabels S Γ) (hf : FiniteReal M)
    (D₀ : KGroup Γ →ₗ[ℂ] ℂ) (p : PairSeries X M.obj ⊤ k) :
    D₀ (reductionColumn M hf X) = ((k).map (fun a ↦ D₀ (irrBasis Γ a))).sum := by
  rw [reduction_class M hf p]
  exact probe_sum D₀ k

end BMSZ.Counting.Continuation.AV.Packet
