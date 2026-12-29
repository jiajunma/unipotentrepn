import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-! # The metric identity in a spectral basis -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.PolarPath
open Matrix
open scoped ComplexConjugate

theorem positive_preserves {ι : Type} [Fintype ι] [DecidableEq ι] (J A : Matrix ι ι ℂ)
    (h : Aᴴ * J * A = J) (k : A * J * Aᴴ = J) :
    (Aᴴ * A) * J * (Aᴴ * A) = J := by
  calc
    (Aᴴ * A) * J * (Aᴴ * A) = Aᴴ * (A * J * Aᴴ) * A := by simp only [mul_assoc]
    _ = Aᴴ * J * A := by rw [k]
    _ = J := h

theorem metric_to_basis {ι : Type} [Fintype ι] [DecidableEq ι] (W D P J : Matrix ι ι ℂ)
    (h : P * J * P = J) (hP : P = W * D * Wᴴ) (hw : Wᴴ * W = 1) :
    D * (Wᴴ * J * W) * D = Wᴴ * J * W := by
  have hw' : Wᴴ * P = D * Wᴴ := by
    rw [hP]
    calc
      Wᴴ * (W * D * Wᴴ) = (Wᴴ * W) * D * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = D * Wᴴ := by rw [hw, one_mul]
  have hp' : P * W = W * D := by
    rw [hP]
    calc
      W * D * Wᴴ * W = W * D * (Wᴴ * W) := Matrix.mul_assoc (W * D) Wᴴ W
      _ = W * D := by rw [hw, mul_one]
  calc
    D * (Wᴴ * J * W) * D = (D * Wᴴ) * J * (W * D) := by simp only [Matrix.mul_assoc]
    _ = (Wᴴ * P) * J * (P * W) := by rw [hw', hp']
    _ = Wᴴ * (P * J * P) * W := by simp only [Matrix.mul_assoc]
    _ = Wᴴ * J * W := by rw [h]

end BMSZ.Theory.Paper.JAMS.PolarPath
