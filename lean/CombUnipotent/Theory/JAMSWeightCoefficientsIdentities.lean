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

theorem inner_pullback {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : V →L[ℂ] H) :
    ∃ B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ, ∀ x y, B x y = ⟪T x, T y⟫_ℂ := by
  refine ⟨{ toFun := fun x => { toFun := fun y => ⟪T x, T y⟫_ℂ, map_add' := ?_, map_smul' := ?_ }, map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro y z
    simp [map_add, inner_add_right]
  · intro c y
    simp [map_smul, inner_smul_right, smul_eq_mul]
  · intro x y
    ext z
    simp [map_add, inner_add_left]
  · intro c x
    ext z
    simp [map_smul, inner_smul_left, smul_eq_mul]
  · intro x y
    rfl

theorem inner_diagonal_pos {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {x : H}
    (hx : x ≠ 0) :
    0 < (⟪x, x⟫_ℂ).re := by
  rw [inner_self_eq_norm_sq_to_K]
  simpa [pow_two] using pow_pos (norm_pos_iff.mpr hx) 2

end BMSZ.Theory.Paper.JAMS.CompactRow
