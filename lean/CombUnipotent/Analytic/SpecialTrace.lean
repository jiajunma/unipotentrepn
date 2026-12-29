import CombUnipotent.Analytic.UnitModel
import Mathlib.Algebra.Lie.Classical
import Mathlib.Analysis.Matrix.Normed

/-! # Trace constraints from the adjoint equations -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap LieModule Filter Topology
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem matrix_neutral_trace {ι : Type*} [Fintype ι] [DecidableEq ι] {h e f : Matrix ι ι ℂ} (t :
    Triple h e f) :
    h.trace = 0 := by
  rcases t with ht | ht
  · rw [← ht.lie_e_f]
    exact LieAlgebra.matrix_trace_commutator_zero ι ℂ e f
  · rw [ht.1]
    simp

theorem matrix_raising_trace {ι : Type*} [Fintype ι] [DecidableEq ι] {h e f : Matrix ι ι ℂ} (t :
    Triple h e f) :
    e.trace = 0 := by
  rcases t with ht | ⟨_, e0, _⟩
  · have htr := LieAlgebra.matrix_trace_commutator_zero ι ℂ h e
    rw [ht.lie_h_e_nsmul, two_smul, Matrix.trace_add] at htr
    exact add_self_eq_zero.mp htr
  · simp [e0]

theorem matrix_lowering_trace {ι : Type*} [Fintype ι] [DecidableEq ι] {h e f : Matrix ι ι ℂ} (t :
    Triple h e f) :
    f.trace = 0 := by
  change IsSl2Triple h e f ∨ (h = 0 ∧ e = 0 ∧ f = 0) at t
  rcases t with t | ⟨h0, e0, f0⟩
  · have htr := LieAlgebra.matrix_trace_commutator_zero ι ℂ h f
    rw [t.lie_h_f_nsmul, two_smul, Matrix.trace_neg, Matrix.trace_add] at htr
    linear_combination (-1 / 2 : ℂ) * htr
  · simp [f0]

theorem matrix_weight_trace {ι : Type*} [Fintype ι] [DecidableEq ι] {h x : Matrix ι ι ℂ} {a : ℂ}
    (ha : a ≠ 0) (hx : ⁅h, x⁆ = a • x) :
    x.trace = 0 := by
  have htr := LieAlgebra.matrix_trace_commutator_zero ι ℂ h x
  rw [hx, Matrix.trace_smul, smul_eq_mul] at htr
  exact (mul_eq_zero.mp htr).resolve_left ha

theorem matrix_trace_conjugation {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (Matrix ι ι ℂ)ˣ) (x :
    Matrix ι ι ℂ) :
    (g.val * x * (g⁻¹).val).trace = x.trace := by
  rw [Matrix.trace_mul_comm (g.val * x) (g⁻¹).val, ← mul_assoc, Units.inv_mul, one_mul]

theorem matrix_pairing_traceless {ι : Type*} [Fintype ι] [DecidableEq ι] (x y z : Matrix ι ι ℂ) :
    Matrix.trace (⁅x, y⁆ * z) = Matrix.trace (x * ⁅y, z⁆) := by
  change Matrix.trace ((x * y - y * x) * z) =
    Matrix.trace (x * (y * z - z * y))
  simp only [sub_mul, mul_sub, Matrix.trace_sub, mul_assoc]
  refine congrArg (fun t => Matrix.trace (x * (y * z)) - t) ?_
  simpa only [mul_assoc] using Matrix.trace_mul_comm y (x * z)

theorem matrix_scalar_trace_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (z : ℂ) :
    Matrix.trace (z • (1 : Matrix ι ι ℂ)) = 0 ↔ z = 0 := by
  have hcard : (Fintype.card ι : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, mul_eq_zero]
  simp [hcard]

theorem matrix_scalar_decomposition_unique {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {x
    y : Matrix ι ι ℂ} (hx : x.trace = 0) (hy : y.trace = 0) {a b : ℂ} (h : x + a • (1 : Matrix ι ι
    ℂ) = y + b • 1) :
    x = y ∧ a = b := by
  have htrace := congrArg Matrix.trace h
  simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, hx, hy,
    zero_add, smul_eq_mul] at htrace
  have hcard : (Fintype.card ι : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := ι)
  have hab : a = b := mul_right_cancel₀ hcard htrace
  subst b
  exact ⟨add_right_cancel h, rfl⟩

end BMSZ.Counting.Analytic
