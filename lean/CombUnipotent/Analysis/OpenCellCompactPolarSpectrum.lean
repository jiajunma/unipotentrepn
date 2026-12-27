import CombUnipotent.Analysis.OpenCellCompactCanonicalTheorem

/-! # The positive square root on each real eigenspace -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped InnerProductSpace
namespace CompactFlags
variable {E D I : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]

variable {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (w : Fin n → ℝ)

def diagonal : E →ₗ[ℝ] E := b.toBasis.constr ℝ (fun i ↦ w i • b i)

omit [FiniteDimensional ℝ E] in
theorem diagonal_apply (i) : diagonal b w (b i) = w i • b i := b.toBasis.constr_basis _ _ i

omit [FiniteDimensional ℝ E] in
theorem diagonal_inner (i) (x : E) :
    ⟪b i,diagonal b w x⟫_ℝ = w i * ⟪b i,x⟫_ℝ := by
  conv_lhs => rw [← b.sum_repr x]
  simp only [map_sum,map_smul,diagonal_apply,inner_sum,real_inner_smul_right,b.inner_eq_ite]
  simp [b.repr_apply_apply,mul_comm]

omit [FiniteDimensional ℝ E] in
theorem diagonal_isSymmetric : (diagonal b w).IsSymmetric := by
  intro x y
  conv_lhs => rw [← b.sum_repr x]
  conv_rhs => rw [← b.sum_repr x]
  simp only [map_sum,map_smul,diagonal_apply,sum_inner,real_inner_smul_left,diagonal_inner]

omit [FiniteDimensional ℝ E] in
theorem diagonal_on_eigenspace (f : ℝ → ℝ) {T : E →ₗ[ℝ] E} (hs : T.IsSymmetric)
    (h : ∀ i, T (b i) = w i • b i) {x : E} {r : ℝ} (hx : T x = r • x) :
    diagonal b (f ∘ w) x = f r • x := by
  apply b.repr.injective
  ext i
  rw [b.repr_apply_apply,b.repr_apply_apply,diagonal_inner,real_inner_smul_right]
  have he := hs (b i) x
  rw [h,hx,real_inner_smul_left,real_inner_smul_right] at he
  by_cases hz : ⟪b i,x⟫_ℝ = 0
  · rw [hz,mul_zero,mul_zero]
  · rw [Function.comp_apply,mul_right_cancel₀ hz he]

end CompactFlags
end Compact
end BMSZ.Analysis.OpenCell
