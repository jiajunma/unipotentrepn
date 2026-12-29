import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-! # The metric identity in a spectral basis -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.PolarPath
open Matrix
open scoped ComplexConjugate

theorem metric_inverse_order {ι : Type} [Fintype ι] [DecidableEq ι] (J A B : Matrix ι ι ℂ)
    (hJ : J * J = 1) (hAB : A * B = 1) (hA : Aᴴ * J * A = J) :
    A * J * Aᴴ = J := by
  have h₁ : Aᴴ * J = J * B := by
    calc
      Aᴴ * J = Aᴴ * J * (A * B) := by rw [hAB, Matrix.mul_one]
      _ = Aᴴ * J * A * B := by rw [Matrix.mul_assoc (Aᴴ * J) A B]
      _ = J * B := by rw [hA]
  have h₂ : Aᴴ = J * B * J := by
    calc
      Aᴴ = Aᴴ * (J * J) := by rw [hJ, Matrix.mul_one]
      _ = Aᴴ * J * J := by rw [Matrix.mul_assoc]
      _ = J * B * J := by rw [h₁]
  rw [h₂, ← Matrix.mul_assoc (A * J) (J * B) J,
    ← Matrix.mul_assoc (A * J) J B, Matrix.mul_assoc A J J,
    hJ, Matrix.mul_one, hAB, Matrix.one_mul]

theorem metric_from_basis {ι : Type} [Fintype ι] [DecidableEq ι] (W D J : Matrix ι ι ℂ)
    (h : D * (Wᴴ * J * W) * D = Wᴴ * J * W) (hw : W * Wᴴ = 1) :
    (W * D * Wᴴ) * J * (W * D * Wᴴ) = J := by
  calc
    _ = W * (D * (Wᴴ * J * W) * D) * Wᴴ := by simp only [mul_assoc]
    _ = W * (Wᴴ * J * W) * Wᴴ := by rw [h]
    _ = (W * Wᴴ) * J * (W * Wᴴ) := by simp only [mul_assoc]
    _ = J := by rw [hw, one_mul, mul_one]

end BMSZ.Theory.Paper.JAMS.PolarPath
