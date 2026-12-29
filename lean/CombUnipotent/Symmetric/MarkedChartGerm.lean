import CombUnipotent.Symmetric.MarkedChartGermTests
import CombUnipotent.Symmetric.MarkedChartGermExtension
import CombUnipotent.Symmetric.MarkedSmoothSegment

/-! # Local determination of invariant fields by global real tests -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV
open scoped LieGroup Manifold ContDiff
open Set Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : SmoothGroup}

theorem cutoff_product_smooth {b f : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hb : ContDiff ℝ ∞ b) (hs : tsupport b ⊆ U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiff ℝ ∞ (fun x ↦ b x * f x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport b
  · exact chart_cutoff_on hU hb hf (hs hx)
  · exact chart_cutoff_off hx

variable [FiniteDimensional ℝ E] {c : A.G → E}

/-- The open set and the scalar representative may depend on the test. -/
theorem test_pullback_ext (hc : ContMDiff 𝓘(ℝ,A.E) 𝓘(ℝ,E) ∞ c)
    (ht : ∀ u : A.Test, ∃ (U : Set E) (f : E → ℝ), IsOpen U ∧ c 1 ∈ U ∧
      ContDiffOn ℝ ∞ f U ∧ ∀ g, c g ∈ U → u g = f (c g))
    (X Y : A.lie)
    (he : ∀ (f : E → ℝ) (hf : ContDiff ℝ ∞ f),
      X (real_test hc hf) 1 = Y (real_test hc hf) 1) : X = Y := by
  refine derivation_ext_at_one X Y fun u ↦ ?_
  obtain ⟨U, f, hU, hx, hf, hr⟩ := ht u
  obtain ⟨b, hs, hb, h1⟩ := chart_cutoff_exists hU hx
  have eq : real_test hc hb * u = real_test hc (cutoff_product_smooth hU hb hs hf) := by
    ext g
    exact chart_cutoff_identity c u b f hs hr g
  refine chart_cutoff_cancel X Y (real_test hc hb) u h1 (he b hb) ?_
  rw [eq]
  exact he _ _

theorem chart_derivation_ext (hc : ContMDiff 𝓘(ℝ,A.E) 𝓘(ℝ,E) ∞ c)
    {U : Set E} (hU : IsOpen U) (hx : c 1 ∈ U) {r : E → A.G}
    (hr : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,A.E) ∞ r U) (hi : ∀ g, c g ∈ U → r (c g) = g)
    (X Y : A.lie)
    (he : ∀ (f : E → ℝ) (hf : ContDiff ℝ ∞ f),
      X (real_test hc hf) 1 = Y (real_test hc hf) 1) : X = Y := by
  refine test_pullback_ext hc (fun u ↦ ?_) X Y he
  exact ⟨U, fun x ↦ u (r x), hU, hx, smooth_test_inverse hr u,
    fun g hg ↦ congrArg (fun a ↦ u a) (hi g hg).symm⟩

/-- Linear coordinates alone determine the field in the presence of the local inverse. -/
theorem chart_coordinates_ext {ι : Type} [Fintype ι] (B : Basis ι ℝ E)
    (hc : ContMDiff 𝓘(ℝ,A.E) 𝓘(ℝ,E) ∞ c) {U : Set E} (hU : IsOpen U) (hx : c 1 ∈ U)
    {r : E → A.G} (hr : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,A.E) ∞ r U)
    (hi : ∀ g, c g ∈ U → r (c g) = g) (X Y : A.lie)
    (he : ∀ i, X (real_test hc (smooth_real_coordinate B i)) 1 =
      Y (real_test hc (smooth_real_coordinate B i)) 1) : X = Y := by
  refine chart_derivation_ext hc hU hx hr hi X Y fun f hf ↦ ?_
  rw [coordinate_test_chain B hc f hf X, coordinate_test_chain B hc f hf Y]
  simp only [he]

end BMSZ.Counting.Symmetric.Marked.Cartan
