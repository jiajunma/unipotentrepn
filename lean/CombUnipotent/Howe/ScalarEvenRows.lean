import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Odd diagonal and column interchanges on a finite set of words -/

namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar.Orthogonal
open scoped Classical Matrix

/-- A matrix congruent to the identity modulo two has zero complex kernel. -/
theorem mod_two_kernel {W : Type} [Fintype W] [DecidableEq W] (B : Matrix W W ℤ)
    (h : (B.map fun z ↦ (z : ZMod 2)) = 1)
    (v : W → ℂ)
    (hv : (B.map fun z ↦ (z : ℂ)) *ᵥ v = 0) :
  v = 0 := by
  by_contra hv'
  have hdet : (B.map fun z ↦ (z : ℂ)).det = 0 :=
    (Matrix.exists_mulVec_eq_zero_iff (M := B.map fun z ↦ (z : ℂ))).mp ⟨v, hv', hv⟩
  have hzC : (B.det : ℂ) = 0 := by
    rw [Int.cast_det]
    exact hdet
  have hz : B.det = 0 := Int.cast_eq_zero.mp hzC
  have hx : (B.det : ZMod 2) = 1 := by
    rw [Int.cast_det, h, Matrix.det_one]
  rw [hz, Int.cast_zero] at hx
  exact zero_ne_one hx

/-- Reduction of the doubled system uses only the odd diagonal. -/
theorem row_mod_two {W I : Type} [DecidableEq W] (d : ℕ) (U : Finset I) (σ : I → W → W) :
  ((Matrix.of fun x y : W ↦
          (if x = y then 2*(d:ℤ)-1 else 0) +
            2 * ∑ t ∈ U, if σ t x = y then (1:ℤ) else 0).map
          fun z ↦ (z : ZMod 2)) = 1 := by
  ext x y
  simp only [Matrix.map_apply, Matrix.of_apply, Matrix.one_apply]
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hneg1 : (-1 : ZMod 2) = 1 := by decide
  by_cases h : x = y
  · simp only [if_pos h, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_zero,
      Int.cast_sub, Int.cast_one, h2, hneg1, zero_mul, add_zero, zero_sub]
  · simp only [if_neg h, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_zero,
      Int.cast_sub, Int.cast_one, h2, hneg1, zero_mul, add_zero, zero_sub]

/-- The same integer row acts by the required linear combination over the complex numbers. -/
theorem row_complex {W I : Type} [Fintype W] [DecidableEq W] (d : ℕ) (U : Finset I)
    (σ : I → W → W) (v : W → ℂ) (x : W) :
  ((Matrix.of fun x y : W ↦
          (if x = y then 2*(d:ℤ)-1 else 0) +
            2 * ∑ t ∈ U, if σ t x = y then (1:ℤ) else 0).map
          fun z ↦ (z : ℂ)).mulVec v x =
        (2*(d:ℂ)-1)*v x + 2 * ∑ t ∈ U, v (σ t x) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
    Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_ite, Int.cast_sub,
    Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Int.cast_zero,
    add_mul, Finset.sum_add_distrib]
  simp_rw [mul_assoc (2 : ℂ)]
  rw [← Finset.mul_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

/-- Interchange the two column indices of a word, isolating the affected factors. -/
theorem word_switch {I D K : Type} [DecidableEq I] (z : D × D → K → ℂ) (U : Finset I)
    (i : I) (hi : i ∉ U) (t : I) (ht : t ∈ U) (w : I → D × D) :
  (∏ j ∈ insert i U, z ((w j).1, (w (Equiv.swap i t j)).2)) =
        z ((w i).1,(w t).2) * z ((w t).1,(w i).2) *
          ∏ j ∈ U.erase t, z (w j) := by
  rw [Finset.prod_insert hi,
    ← Finset.mul_prod_erase U
      (fun j ↦ z ((w j).1, (w (Equiv.swap i t j)).2)) ht,
    Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hprod :
      (∏ j ∈ U.erase t, z ((w j).1, (w (Equiv.swap i t j)).2)) =
        ∏ j ∈ U.erase t, z (w j) := by
    refine Finset.prod_congr rfl ?_
    intro j hj
    have hjt : j ≠ t := (Finset.mem_erase.mp hj).1
    have hjU : j ∈ U := (Finset.mem_erase.mp hj).2
    have hji : j ≠ i := fun h ↦ hi (h ▸ hjU)
    have hswap : Equiv.swap i t j = j :=
      Equiv.swap_apply_of_ne_of_ne hji hjt
    simpa only [hswap]
  rw [hprod, ← mul_assoc]

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar.Orthogonal
