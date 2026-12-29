import CombUnipotent.Symmetric.MarkedFieldProducts
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Smooth local inverses and extensionality on global tests -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV BMSZ.Counting.Symmetric.Marked.Cartan
open scoped LieGroup Manifold ContDiff
open Set Filter Topology

theorem chart_cutoff_identity {A : SmoothGroup} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : A.G → E) (u : A.Test) (b f : E → ℝ) {U : Set E} (hb : tsupport b ⊆ U)
    (h : ∀ g, c g ∈ U → u g = f (c g)) (g : A.G) :
    b (c g) * u g = b (c g) * f (c g) := by
  by_cases hg : c g ∈ U
  · rw [h g hg]
  · have ht : c g ∉ tsupport b := fun hx => hg (hb hx)
    have hb0 : b (c g) = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp ht).eq_of_nhds
    simp only [hb0, zero_mul]

end BMSZ.Counting.Symmetric.Marked.Cartan
