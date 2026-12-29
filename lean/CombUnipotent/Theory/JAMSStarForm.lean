import CombUnipotent.Theory.JAMSCharacter
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.NoncommRing

/-! # Conjugate transpose and the defining matrix forms -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.AdjointSpace
open BMSZ.Theory.Paper.JAMS Matrix
open scoped ComplexConjugate
attribute [local instance 100] LieRing.ofAssociativeRing

theorem linear_gram (n : ℕ) :
    Family.linear.gram n = 0 := by
  apply Matrix.ext
  intro i j
  simp [Family.gram]

theorem trace_bracket_adjoint {n : ℕ} (x y z : Mat n) :
    (z * (x * y - y * x)ᴴ).trace = ((xᴴ * z - z * xᴴ) * yᴴ).trace := by
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, mul_sub, sub_mul,
    Matrix.trace_sub, ← mul_assoc]
  rw [Matrix.trace_mul_comm (z * yᴴ) xᴴ, mul_assoc xᴴ z yᴴ]

theorem mem_skew_iff {n : ℕ} (J A : Mat n) :
    A ∈ skewAdjointMatricesLieSubalgebra J ↔ Aᵀ * J = J * (-A) := by
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] <;> exact Iff.rfl

theorem bracket_product {U : Type} [Ring U] (a u v : U) :
    a * (u * v) - (u * v) * a = (a * u - u * a) * v + u * (a * v - v * a) := by
  noncomm_ring

end BMSZ.Theory.Paper.JAMS.AdjointSpace
