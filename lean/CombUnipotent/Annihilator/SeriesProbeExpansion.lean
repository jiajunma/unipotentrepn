import CombUnipotent.Annihilator.SeriesReductionData
import CombUnipotent.Annihilator.SeriesProbeRows
import CombUnipotent.Annihilator.WallFibreFinite
import CombUnipotent.Annihilator.PacketBound
import CombUnipotent.Annihilator.Scalar
import CombUnipotent.Annihilator.SeriesProbeSeries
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
variable {ι κ τ Δ β : Type} [Fintype ι] [DecidableEq ι]

/-- The sign identity on simple layers gives an identity on the classes. -/
theorem probe_expansion
    (M : RealLabels S Γ) (hf : FiniteReal M)
    (f : L → HCModule S) (r : L → β) (φ : β → τ → ℂ)
    (T₀ : τ → (ι → Bool) → KGroup Γ →ₗ[ℂ] ℂ)
    (u : L → Finset κ) (F₀ : L → κ → Finset ι) (w : L → κ → ℂ)
    (ht : ∀ i t s, ((reductionList M hf (f i)).map (fun a ↦ T₀ t s (irrBasis Γ a))).sum =
      φ (r i) t * (∑ k ∈ u i, w i k * cubeWord (F₀ i k) s)) :
    ∀ i t s, T₀ t s (reductionColumn M hf (f i)) =
      φ (r i) t * (∑ k ∈ u i, w i k * cubeWord (F₀ i k) s) := by
  intro i t s
  rw [probe_series M hf (T₀ t s) (reduction_filtration M hf (f i))]
  exact ht i t s

end BMSZ.Counting.Continuation.AV.Packet
