import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.Scalar
import CombUnipotent.Annihilator.WallFibreFinite
import CombUnipotent.Annihilator.PacketBound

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

/-- The real label family supplies simultaneous filtrations by simple factors. -/
theorem central_series (M : RealLabels S Γ) (hf : FiniteReal M) (f : L → HCModule S)
    (R : HCModule S → Ω → ℕ)
    (hR : ∀ i (k : List Γ), PairSeries (f i) M.obj ⊤ k → ∀ x, ((k.map M.obj).map (fun Y => R Y x)).sum = R (f i) x) :
    ∀ i, ∃ k : List Γ, PairSeries (f i) M.obj ⊤ k ∧ (∀ a ∈ k, (M.obj a).Simple) ∧
      (∀ x, ((k.map M.obj).map (fun Y => R Y x)).sum = R (f i) x) := by
  intro i
  obtain ⟨k, hk⟩ := hf.1 (f i)
  exact ⟨k, hk, fun a _ => M.simple a, hR i k hk⟩

end BMSZ.Counting.Continuation.AV.Packet
