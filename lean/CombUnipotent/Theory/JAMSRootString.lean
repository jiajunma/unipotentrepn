import Mathlib.Algebra.Lie.Sl2
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-! # Opposite roots and their finite strings of weights -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Highest
open Module

theorem coroot_brackets {n : ℕ} {A : Type} [Ring A] (X : Fin n → Fin n → A)
    (hr : ∀ a b i j, X a b * X i j - X i j * X a b =
      (if b = i then X a j else 0) - (if j = a then X i b else 0))
    (i j : Fin n) (hn : i ≠ j) :
    (X i i - X j j) * X i j - X i j * (X i i - X j j) = X i j + X i j ∧
      (X i i - X j j) * X j i - X j i * (X i i - X j j) = -(X j i + X j i) := by
  have h₁ : X i i * X i j - X i j * X i i = X i j := by
    simpa [hn, Ne.symm hn] using hr i i i j
  have h₂ : X j j * X i j - X i j * X j j = -X i j := by
    simpa [hn, Ne.symm hn] using hr j j i j
  have h₃ : X i i * X j i - X j i * X i i = -X j i := by
    simpa [hn, Ne.symm hn] using hr i i j i
  have h₄ : X j j * X j i - X j i * X j j = X j i := by
    simpa [hn, Ne.symm hn] using hr j j j i
  constructor
  · calc
      (X i i - X j j) * X i j - X i j * (X i i - X j j) =
          (X i i * X i j - X i j * X i i) -
            (X j j * X i j - X i j * X j j) := by noncomm_ring
      _ = X i j - -X i j := by rw [h₁, h₂]
      _ = X i j + X i j := by abel
  · calc
      (X i i - X j j) * X j i - X j i * (X i i - X j j) =
          (X i i * X j i - X j i * X i i) -
            (X j j * X j i - X j i * X j j) := by noncomm_ring
      _ = -X j i - X j i := by rw [h₃, h₄]
      _ = -(X j i + X j i) := by abel

theorem diagonal_square {V : Type} [AddCommGroup V] [Module ℂ V] (H : Module.End ℂ V) (v : V)
    (a : ℂ) (ha : H v = a • v) :
    H (H v) = a ^ 2 • v := by
  rw [ha, map_smul, ha, smul_smul, pow_two]

theorem trace_vector {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (H : Fin n → Module.End ℂ V) (hz : (∑ k, H k) = 0) (v : V) :
    ∑ k, H k v = 0 := by
  have h := congrArg (fun f : Module.End ℂ V => f v) hz
  simpa [LinearMap.sum_apply] using h

end BMSZ.Theory.Paper.JAMS.Highest
