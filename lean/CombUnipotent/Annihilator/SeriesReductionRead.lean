import CombUnipotent.Annihilator.SeriesReductionData
import CombUnipotent.Annihilator.Scalar
import CombUnipotent.Annihilator.WallFibreFinite
import CombUnipotent.Annihilator.PacketBound
import CombUnipotent.Annihilator.SeriesReductionTest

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

/-- Evaluate the rank of the parent by the chosen list. -/
theorem reduction_read (M : RealLabels S Γ)
    (hf : FiniteReal M)
    (R : HCModule S → Ω → ℕ)
    (p : PairSeries X M.obj ⊤ k)
    (h : ∀ x, ((k.map M.obj).map (fun Y => R Y x)).sum = R X x)
    (x : Ω) :
    ((reductionList M hf X).map (fun a ↦ R (M.obj a) x)).sum = R X x := by
  have ht := reduction_test M hf p (fun a ↦ R (M.obj a) x)
  rw [ht]
  simpa [List.map_map, Function.comp_def] using h x

end BMSZ.Counting.Continuation.AV.Packet
