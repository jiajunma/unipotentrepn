import CombUnipotent.Annihilator.SeriesReductionData
import CombUnipotent.Annihilator.SeriesProbeRows
import CombUnipotent.Annihilator.WallFibreFinite
import CombUnipotent.Annihilator.PacketBound
import CombUnipotent.Annihilator.Scalar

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

/-- A linear test on the Grothendieck group adds over occurrences. -/
theorem probe_sum (D₀ : KGroup Γ →ₗ[ℂ] ℂ) (l : List Γ) :
    D₀ (classOf l) = (l.map (fun a ↦ D₀ (irrBasis Γ a))).sum := by
  induction l with
  | nil => simp [classOf]
  | cons a l ih =>
    simp only [classOf, List.map_cons, List.sum_cons] at ih ⊢
    rw [map_add, ih]

end BMSZ.Counting.Continuation.AV.Packet
