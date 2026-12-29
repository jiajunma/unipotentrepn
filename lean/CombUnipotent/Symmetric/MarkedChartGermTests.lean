import CombUnipotent.Symmetric.MarkedFieldProducts
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Cutoffs and the action of invariant derivations on local representatives -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV BMSZ.Counting.Symmetric.Marked.Cartan
open scoped LieGroup Manifold ContDiff
open Set Filter Topology

theorem chart_cutoff_exists {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {x : E} {U : Set E} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ b : E → ℝ, tsupport b ⊆ U ∧ ContDiff ℝ ∞ b ∧ b x = 1 := by
  rcases exists_contDiff_tsupport_subset (n := ⊤) (hU.mem_nhds hx) with
    ⟨b, hsupp, -, hdiff, -, hxb⟩
  exact ⟨b, hsupp, hdiff, hxb⟩

theorem chart_cutoff_off {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b f : E → ℝ}
    {x : E} (h : x ∉ tsupport b) :
    ContDiffAt ℝ ∞ (fun y ↦ b y * f y) x := by
  refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
  change b y = 0 at hy
  change b y * f y = 0
  rw [hy, zero_mul]

theorem chart_cutoff_on {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b f : E → ℝ}
    {U : Set E} (hU : IsOpen U) (hb : ContDiff ℝ ∞ b) (hf : ContDiffOn ℝ ∞ f U) {x : E}
    (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (fun y ↦ b y * f y) x := by exact hb.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hx))

theorem chart_cutoff_cancel {A : SmoothGroup} (X Y : A.lie) (b u : A.Test) (hb : b 1 = 1)
    (he : X b 1 = Y b 1) (hp : X (b * u) 1 = Y (b * u) 1) :
    X u 1 = Y u 1 := by
  rw [test_product_apply X b u 1, test_product_apply Y b u 1] at hp
  simp only [hb, he, one_mul] at hp
  exact add_right_cancel hp

theorem derivation_ext_at_one {A : SmoothGroup} (X Y : A.lie) (h : ∀ u : A.Test, X u 1 = Y u 1) :
    X = Y := by
  apply LeftInvariantDerivation.ext
  intro u
  refine DFunLike.ext _ _ (fun g => ?_)
  rw [← left_test_value X g u, ← left_test_value Y g u]
  exact h (u.comp (𝑳 𝓘(ℝ, A.E) g))

theorem smooth_test_inverse {A : SmoothGroup} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {r : E → A.G} (hr : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,A.E) ∞ r U) (u : A.Test) :
    ContDiffOn ℝ ∞ (fun x ↦ u (r x)) U := by
  exact contMDiffOn_iff_contDiffOn.mp (u.contMDiff.comp_contMDiffOn hr)

end BMSZ.Counting.Symmetric.Marked.Cartan
