import CombUnipotent.Analytic.SpecialSpace
import CombUnipotent.Analytic.SpecialTrace

/-! # The two components of the trace splitting -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap LieModule Filter Topology
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] BMSZ.Counting.Analytic.restrictedComplexLie

theorem scalar_part_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
    scalarPart X = (Fintype.card ι : ℂ)⁻¹ * X.trace := by simp [scalarPart]

theorem trace_free_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
    traceFree X = X - scalarPart X • 1 := by rfl

theorem scalar_part_of_scalar {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (a : ℂ) :
    scalarPart (a • (1 : Matrix ι ι ℂ)) = a := by
  have hc : (Fintype.card ι : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := ι)
  change (Fintype.card ι : ℂ)⁻¹ * Matrix.trace (a • (1 : Matrix ι ι ℂ)) = a
  rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_one]
  rw [mul_comm a]
  exact inv_mul_cancel_left₀ hc a

theorem trace_free_trace {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (X : Matrix ι ι ℂ) :
    (traceFree X).trace = 0 := by
  have hcard : (Fintype.card ι : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  change (X - ((Fintype.card ι : ℂ)⁻¹ * X.trace) • 1).trace = 0
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
    mul_right_comm, inv_mul_cancel₀ hcard, one_mul, sub_self]

theorem trace_free_of_trace_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ} (hx :
    X.trace = 0) :
    traceFree X = X := by
  change X - ((Fintype.card ι : ℂ)⁻¹ * X.trace) • (1 : Matrix ι ι ℂ) = X
  simp [hx]

theorem matrix_split_trace {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
    traceFree X + scalarPart X • 1 = X := by
  change X - scalarPart X • (1 : Matrix ι ι ℂ) + scalarPart X • (1 : Matrix ι ι ℂ) = X
  exact sub_add_cancel X (scalarPart X • (1 : Matrix ι ι ℂ))

theorem scalar_part_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (X : Matrix ι ι
    ℂ) :
    scalarPart X = 0 ↔ X.trace = 0 := by
  have h : (Fintype.card ι : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  change (Fintype.card ι : ℂ)⁻¹ * X.trace = 0 ↔ X.trace = 0
  simp [mul_eq_zero, h]

theorem trace_free_scalar {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (a : ℂ) :
    traceFree (a • (1 : Matrix ι ι ℂ)) = 0 := by
  have hcard : (Fintype.card ι : ℂ) ≠ 0 := by
    have hnat : Fintype.card ι ≠ 0 := Fintype.card_ne_zero
    exact_mod_cast hnat
  have hs : scalarPart (a • (1 : Matrix ι ι ℂ)) = a := by
    change (Fintype.card ι : ℂ)⁻¹ * (a • (1 : Matrix ι ι ℂ)).trace = a
    rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, mul_comm a, ← mul_assoc,
      inv_mul_cancel₀ hcard, one_mul]
  change (a • (1 : Matrix ι ι ℂ)) -
    scalarPart (a • (1 : Matrix ι ι ℂ)) • (1 : Matrix ι ι ℂ) = 0
  rw [hs, sub_self]

theorem trace_free_lie {ι : Type*} [Fintype ι] [DecidableEq ι] (X Y : Matrix ι ι ℂ) :
    traceFree ⁅X, Y⁆ = ⁅X, Y⁆ := by
  change ⁅X, Y⁆ - ((Fintype.card ι : ℂ)⁻¹ * Matrix.trace ⁅X, Y⁆) • (1 : Matrix ι ι ℂ) = ⁅X, Y⁆
  rw [LieAlgebra.matrix_trace_commutator_zero, mul_zero, zero_smul, sub_zero]

theorem trace_free_bracket {ι : Type*} [Fintype ι] [DecidableEq ι] (X Y : Matrix ι ι ℂ) :
    ⁅traceFree X, traceFree Y⁆ = ⁅X, Y⁆ := by
  have hX : traceFree X =
      X - scalarPart X • (1 : Matrix ι ι ℂ) := rfl
  have hY : traceFree Y =
      Y - scalarPart Y • (1 : Matrix ι ι ℂ) := rfl
  rw [hX, hY]
  change (X - scalarPart X • (1 : Matrix ι ι ℂ)) *
        (Y - scalarPart Y • (1 : Matrix ι ι ℂ)) -
      (Y - scalarPart Y • (1 : Matrix ι ι ℂ)) *
        (X - scalarPart X • (1 : Matrix ι ι ℂ)) =
    X * Y - Y * X
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    smul_sub, smul_add, smul_smul, mul_comm]
  abel

end BMSZ.Counting.Analytic
