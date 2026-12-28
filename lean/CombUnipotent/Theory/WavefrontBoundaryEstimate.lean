import CombUnipotent.Theory.WavefrontBoundaryTube

/-! # Summation on a neighborhood of a boundary point -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology Module
open scoped Classical ENNReal

variable {E : Type} [TopologicalSpace E] [MeasurableSpace E] {μ : Measure E}

variable {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N]
    {A : N ≃L[ℝ] N} {r R : ℝ}

variable {T : Type} {B : Set T} {Ψ : T × N → E} {f : E → E} {O : Set E}

theorem finiteAt_of_tube [TopologicalSpace T] [ProperSpace N]
    (hr₀ : 0 ≤ r) (hr : r < 1) (hA : ∀ x, ‖A x‖ ≤ r * ‖x‖)
    (hR : 0 < R) (hb : IsCompact B)
    (he : ∀ u ∈ B, ∀ v ∈ Metric.closedBall (0 : N) R, f (Ψ (u,v)) = Ψ (u,A v))
    (h₀ : ∀ u ∈ B, Ψ (u,0) ∉ O)
    (hΨ : ContinuousOn Ψ (B ×ˢ Metric.closedBall 0 R))
    (hf : ContinuousOn f (Ψ '' (B ×ˢ Metric.closedBall 0 R)))
    (ho : ∀ᵐ y ∂μ, y ∈ O)
    {x : E} (hx : ∀ᶠ y in 𝓝 x, y ∈ O → y ∈ Ψ '' (B ×ˢ Metric.closedBall 0 R))
    (hm : ∀ u ∈ B, ∀ v ∈ Metric.closedBall (0 : N) R, v ≠ 0 → FiniteAt μ (Ψ (u,v)))
    {c : ℝ≥0∞} (hc : c < 1)
    (hw : ∀ K ⊆ Ψ '' (B ×ˢ Metric.closedBall 0 R), IsCompact K → μ (f '' K) ≤ c * μ K) :
    FiniteAt μ x := by
  have h : Contracting μ f (Ψ '' (B ×ˢ Metric.closedBall 0 R)) c :=
    ⟨hc,tube_stable hr hA he,hf,hw⟩
  have hs : B ×ˢ normalShell A R ⊆ B ×ˢ Metric.closedBall 0 R :=
    fun _ hy ↦ ⟨hy.1,hy.2.1⟩
  apply h.finiteAt (Set.image_mono hs)
    ((hb.prod (normalShell_compact A R)).image_of_continuousOn (hΨ.mono hs)) _ ho hx
  · exact fun _ hy ↦ tube_cover hr₀ hr hA he h₀ ⟨hy.1 hy.2,hy.2⟩
  · rintro _ ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
    exact hm u hu v hv.1 (normalShell_ne_zero hR hv)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
