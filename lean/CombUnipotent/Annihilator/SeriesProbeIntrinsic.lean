import CombUnipotent.Annihilator.SeriesReductionData
import CombUnipotent.Annihilator.SeriesProbeRows
import CombUnipotent.Annihilator.WallFibreFinite
import CombUnipotent.Annihilator.PacketBound
import CombUnipotent.Annihilator.Scalar
import CombUnipotent.Annihilator.SeriesProbeColumns
import CombUnipotent.Annihilator.SeriesProbeExpansion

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

/-- Separation from the sign expansion on occurrences. -/
theorem probe_intrinsic (M : RealLabels S Γ)
    (hf : FiniteReal M)
    (f : L → HCModule S)
    (r : L → β)
    (φ : β → τ → ℂ)
    (T₀ : τ → (ι → Bool) → KGroup Γ →ₗ[ℂ] ℂ)
    (u : L → Finset κ)
    (F₀ : L → κ → Finset ι)
    (w : L → κ → ℂ)
    (ht : ∀ i t s, ((reductionList M hf (f i)).map (fun a ↦ T₀ t s (irrBasis Γ a))).sum = φ (r i) t * (∑ k ∈ u i, w i k * cubeWord (F₀ i k) s))
    (p : L → Δ)
    (A₀ : L → Finset ι)
    (hd : ∀ i j, p i = p j → r i = r j → i = j)
    (hsep : ∀ i j k, k ∈ u j → A₀ i = F₀ j k → p i = p j)
    (hn : ∀ i, probeWeight (A₀ i) (u i) (F₀ i) (w i) ≠ 0)
    (hφ : LinearIndependent ℂ φ) :
    LinearIndependent ℂ (fun i ↦ reductionColumn M hf (f i)) := by
  exact probe_columns M hf f r φ T₀ u F₀ w
    (probe_expansion M hf f r φ T₀ u F₀ w ht) p A₀ hd hsep hn hφ

end BMSZ.Counting.Continuation.AV.Packet
