import CombUnipotent.Theory.Continuous
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Quaternion
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Instances.Matrix

/-! # Scalar coefficients, unit vectors and matrices of size one -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.SplitCenter
open BMSZ.Theory Matrix

theorem coefficient_shift {G : Type} [Group G] (X : Action G) (c : ℝ → G)
    (ha : ∀ u v, c (u + v) = c u * c v) (x : X.V) (L : X.V →L[ℂ] ℂ) (t : ℝ) :
    (fun s ↦ L (X.act (c s) (X.act (c t) x))) = fun s ↦ L (X.act (c (s + t)) x) := by
  funext s
  rw [ha, map_mul] <;> rfl

theorem scalar_continuous {R : Type} [Ring R] [TopologicalSpace R] {n : ℕ} :
    Continuous (Matrix.scalar (Fin n) : R → Matrix (Fin n) (Fin n) R) := by
  apply continuous_matrix
  intro i j
  by_cases h : i = j
  · subst j
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq]
    exact continuous_id
  · simp only [Matrix.scalar_apply, Matrix.diagonal_apply, if_neg h]
    exact continuous_const

end BMSZ.Theory.Paper.JAMS.SplitCenter
