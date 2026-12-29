import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Tactic.Linarith

/-! # Compact unitary subsets and skew exponentials -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open Matrix

theorem quaternion_star_norm (q : Quaternion ℝ) :
    (star q * q).re = ‖q‖ * ‖q‖ := by
  rw [Quaternion.star_mul_self, Quaternion.re_coe, Quaternion.normSq_eq_norm_mul_self]

theorem quaternion_unitary_column {m : ℕ} (A : Matrix (Fin m) (Fin m) (Quaternion ℝ))
    (ha : star A * A = 1) (j : Fin m) :
    (∑ i, star (A i j) * A i j) = 1 := by
  have h := congrArg (fun X : Matrix (Fin m) (Fin m) (Quaternion ℝ) => X j j) ha
  simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] using h

theorem unitary_range_mul {R : Type} [Monoid R] [StarMul R] {x y : Rˣ}
    (hx : x ∈ Set.range (Unitary.toUnits : unitary R → Rˣ)) (hy : y.val ∈ unitary R) :
    (x * y).val ∈ unitary R := by
  rcases hx with ⟨u, rfl⟩
  exact (unitary R).mul_mem u.property hy

end BMSZ.Theory.Paper.JAMS.Minimal
