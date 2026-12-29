import CombUnipotent.Symmetric.MarkedSmoothActionReal
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Test identities for real linear coordinates on operators -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV BMSZ.Counting.Symmetric.Marked.Cartan
open scoped LieGroup Manifold ContDiff
attribute [local instance 100] LieRing.ofAssociativeRing

theorem real_dual_from_complex {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (L : Dual ℝ E) :
    ∃ P : Dual ℂ E, ∀ y, L y = (P y).re := by
  refine ⟨L.extendRCLike, ?_⟩
  intro y
  exact (Module.Dual.re_extendRCLike_apply (𝕜 := ℂ) L y).symm

theorem operator_complex_split {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {ι : Type} [Fintype ι] (B : Basis ι ℂ V)
    (P : ι → V →ₗ[ℂ] (V →L[ℂ] V)) (T : V →L[ℂ] V) (h : (∑ i, P i (T (B i))) = T)
    (L : Dual ℂ (V →L[ℂ] V)) :
    (L T).re = ∑ i, (L.comp (P i) (T (B i))).re := by
  have h0 := congrArg (fun F ↦ (L F).re) h.symm
  change (L T).re = (L (∑ i, P i (T (B i)))).re at h0
  rw [map_sum, Complex.re_sum] at h0
  exact h0

end BMSZ.Counting.Symmetric.Marked.Cartan
