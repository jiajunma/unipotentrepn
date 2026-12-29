import CombUnipotent.Symmetric.MarkedSmoothActionReal
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Real operator functionals and the real parts of matrix coefficients -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV BMSZ.Counting.Symmetric.Marked.Cartan
open scoped LieGroup Manifold ContDiff
attribute [local instance 100] LieRing.ofAssociativeRing

theorem operator_column_exists {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (c : V →L[ℂ] ℂ) :
    ∃ P : V →ₗ[ℂ] (V →L[ℂ] V), ∀ v w, P v w = c w • v := by
  exact ⟨c.smulRightₗ (T := ℂ) (M₂ := V), fun _ _ ↦ rfl⟩

theorem operator_column_sum {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {ι : Type} [Fintype ι] (B : Basis ι ℂ V)
    (P : ι → V →ₗ[ℂ] (V →L[ℂ] V)) (hp : ∀ i v w, P i v w = B.coord i w • v) (T : V →L[ℂ] V) :
    (∑ i, P i (T (B i))) = T := by
  apply ContinuousLinearMap.ext
  intro w
  let ev : (V →L[ℂ] V) →+ V :=
    { toFun := fun F => F w
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change ev (∑ i, P i (T (B i))) = T w
  rw [map_sum]
  change (∑ i, P i (T (B i)) w) = T w
  have h := congrArg T (B.sum_repr w)
  rw [map_sum] at h
  simp only [map_smul] at h
  calc
    (∑ i, P i (T (B i)) w) = ∑ i, B.coord i w • T (B i) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hp i (T (B i)) w
    _ = T w := h

theorem coefficient_real_test {A : SmoothGroup} (X : A.lie) {f : A.G → ℂ} {z : ℂ}
    (h : A.Differential X f z) :
    ∃ u : A.Test, (∀ a, u a = (f a).re) ∧ X u 1 = z.re := by
  obtain ⟨u, v, hf, hz⟩ := h
  refine ⟨u, ?_, ?_⟩
  · intro a
    rw [hf a]
    simp [Complex.mul_re]
  · rw [hz]
    simp [Complex.mul_re]

theorem real_test_finite_sum {A : SmoothGroup} (X : A.lie) {ι : Type} (s : Finset ι)
    (f : ι → A.G → ℝ) (z : ι → ℝ) (h : ∀ i, ∃ u : A.Test, (∀ a, u a = f i a) ∧ X u 1 = z i) :
    ∃ u : A.Test, (∀ a, u a = ∑ i ∈ s, f i a) ∧ X u 1 = ∑ i ∈ s, z i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨0, ?_, ?_⟩
      · intro a
        simp
      · simp
  | insert i s hi ih =>
      obtain ⟨u, hu, hXu⟩ := h i
      obtain ⟨v, hv, hXv⟩ := ih
      refine ⟨u + v, ?_, ?_⟩
      · intro a
        change u a + v a = _
        rw [hu a, hv a, Finset.sum_insert hi]
      · rw [map_add]
        change X u 1 + X v 1 = _
        rw [hXu, hXv, Finset.sum_insert hi]

theorem real_test_derivative_unique {A : SmoothGroup} (X : A.lie) (u v : A.Test)
    (h : ∀ a, u a = v a) :
    X u 1 = X v 1 := by
  have huv : u = v := DFunLike.ext _ _ h
  exact congrArg (fun w => X w 1) huv

end BMSZ.Counting.Symmetric.Marked.Cartan
