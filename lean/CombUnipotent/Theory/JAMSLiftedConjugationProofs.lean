import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.Linarith

/-! # Conjugated paths, real velocities and the remaining signatures -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo
open Matrix

theorem transport_real_derivative (a : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (z : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (Y : Matrix (Fin 2) (Fin 2) ℝ)
    (e : ∀ t i j, z t i j = (a t i j : ℂ)) (h : ∀ i j, HasDerivAt (fun t ↦ a t i j) (Y i j) 0)
    (i j : Fin 2) :
    HasDerivAt (fun t ↦ z t i j) ((Y i j : ℝ) : ℂ) 0 := by
  rw [show (fun t ↦ z t i j) = (fun t ↦ (a t i j : ℂ)) from
    funext (fun t ↦ e t i j)]
  exact (h i j).ofReal_comp

theorem small_indefinite_signature (z : ℕ × ℕ) (hp : 0 < z.1) (hq : 0 < z.2)
    (ht : ¬ 3 ≤ z.1 + z.2) :
    z = (1, 1) := by
  apply Prod.ext
  · change z.1 = 1
    omega
  · change z.2 = 1
    omega

theorem cover_even_or_odd (n : ℕ) (h : n % 2 = 1 → False) :
    n % 2 = 0 := by
  exact (Nat.mod_two_eq_zero_or_one n).resolve_right h

end BMSZ.Theory.Paper.JAMS.RankTwo
