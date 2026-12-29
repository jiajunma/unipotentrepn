import CombUnipotent.Howe.FrequencyBounds

/-!
# Fourier support cannot be contained in a region of contraction

At a support point at least one of the tested multipliers is large.
The constant depends only on the number of operators. In particular,
it is independent of a group translate and of its seminorm bound.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Filter Topology
open scoped SchwartzMap ContDiff

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {ι : Type} [Fintype ι]

def Frequency.At (L : 𝓢(V, ℂ) → ℂ) (x : V) : Prop :=
  ∀ U ∈ 𝓝 x, ∃ ψ : 𝓢(V, ℂ), tsupport ψ ⊆ U ∧ L ψ ≠ 0

theorem frequency_exclusion (f : 𝓢(V, ℂ) ≃L[ℂ] 𝓢(V, ℂ))
    (A : ι → 𝓢(V, ℂ) → 𝓢(V, ℂ)) (m : ι → V → ℂ)
    (ha : ∀ i φ x, f.symm (A i (f φ)) x = m i x * φ x) (hd : ∀ i, ContDiff ℝ ∞ (m i))
    (M : 𝓢(V, ℂ) →L[ℂ] ℂ) {ξ : V} (hξ : Frequency.At (fun φ ↦ M (f φ)) ξ)
    (l : 𝓢(V, ℂ) → ℝ) (h : ∀ φ, l φ ≤ 2 * ∑ i, l (A i φ))
    (hu : ∃ u : Seminorm ℂ 𝓢(V, ℂ), Continuous u ∧ ∀ φ, l φ ≤ u φ)
    {C : ℝ} (hC : 0 ≤ C) (he : ∀ φ, ‖M φ‖ ≤ C * l φ) :
    ¬ (∀ i, ‖m i ξ‖ < Frequency.rate ι/2) := by
  intro hx
  have ht : ∀ᶠ y in 𝓝 ξ, ∀ i, ‖m i y‖ < Frequency.rate ι/2 :=
    eventually_all.mpr fun i ↦ ((hd i).continuous.norm.tendsto ξ).eventually (gt_mem_nhds (hx i))
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ht
  obtain ⟨ψ, hψ, hM⟩ := hξ _ (Metric.closedBall_mem_nhds ξ hr)
  obtain ⟨u, hc, hb⟩ := hu
  let B (i) (φ) := f.symm (A i (f φ))
  have hB (φ) : l (f φ) ≤ 2 * ∑ i, l (f (B i φ)) := by simpa [B] using h (f φ)
  have hz : l (f ψ) ≤ 0 := Frequency.exclude B ψ m ha hψ (isCompact_closedBall ξ r)
    hd (fun i _ hy ↦ (hs hy i).le) (u.comp f.toContinuousLinearMap.toLinearMap)
      (hc.comp f.continuous) (l ∘ f) (fun φ ↦ hb _) hB
  exact hM (norm_le_zero_iff.mp ((he _).trans (mul_nonpos_of_nonneg_of_nonpos hC hz)))

end BMSZ.Howe.Scale
