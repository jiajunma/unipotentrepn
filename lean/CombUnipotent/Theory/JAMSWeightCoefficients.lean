import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.ContinuousMap.Algebra

/-! # Inner products and weak compact derivatives -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.CompactRow
open scoped ComplexConjugate InnerProductSpace

theorem weak_pair_inverse {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (U : ℝ → V →L[ℂ] V) (B : V → V → ℂ) (h0 : ∀ x, U 0 x = x)
    (hadd : ∀ s t x, U (s + t) x = U s (U t x)) (hi : ∀ t x y, B (U t x) (U t y) = B x y)
    (t : ℝ) (x y : V) :
    B x (U t y) = B (U (-t) x) y := by
  have h := hi t (U (-t) x) y
  rw [← hadd t (-t) x, add_neg_cancel, h0] at h
  exact h

end BMSZ.Theory.Paper.JAMS.CompactRow
