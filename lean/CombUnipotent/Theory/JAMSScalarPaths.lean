import CombUnipotent.Theory.Continuous
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Quaternion
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Instances.Matrix

/-! # Scalar coefficients, unit vectors and matrices of size one -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.SplitCenter
open BMSZ.Theory Matrix

theorem derivative_from_shift (f : ℝ → ℂ) (t : ℝ) (h : HasDerivAt (fun s ↦ f (s + t)) 0 0) :
    HasDerivAt f 0 t := by
  let q : ℝ → ℂ := fun s ↦ f (s + t)
  have h' : HasDerivAt q 0 (t - t) := by
    rw [sub_self]
    exact h
  simpa only [q, sub_add_cancel] using h'.comp_sub_const t t

theorem constant_coefficient (f : ℝ → ℂ) (hf : ∀ t, HasDerivAt f 0 t) (t : ℝ) :
    f t = f 0 := by
  exact is_const_of_deriv_eq_zero (fun s ↦ (hf s).differentiableAt) (fun s ↦ (hf s).deriv) t 0

theorem operator_of_coefficients {G : Type} [Group G] (X : Action G) (c : ℝ → G)
    [SeparatingDual ℂ X.V] (hc : c 0 = 1)
    (h : ∀ (x : X.V) (L : X.V →L[ℂ] ℂ) (t : ℝ), L (X.act (c t) x) = L (X.act (c 0) x)) (t : ℝ) :
    X.act (c t) = 1 := by
  apply LinearMap.ext
  intro x
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  simpa [hc] using h x L t

theorem exp_entry_derivative (z : ℂ) :
    HasDerivAt (fun s : ℝ ↦ (Real.exp s : ℂ) * z) z 0 := by simpa using ((Real.hasDerivAt_exp 0).ofReal_comp.mul_const z)

theorem unitary_of_real_norm (x : ℝ) (hx : ‖x‖ = 1) :
    x ∈ _root_.unitary ℝ := by
  have hx' : |x| = 1 := by
    simpa [Real.norm_eq_abs] using hx
  have hs : x ^ 2 = 1 := by
    rw [← sq_abs, hx']
    simp
  have h : x * x = 1 := by
    simpa [pow_two] using hs
  change star x * x = 1 ∧ x * star x = 1
  simp [h]

theorem unitary_of_quaternion_norm (x : Quaternion ℝ) (hx : ‖x‖ = 1) :
    x ∈ _root_.unitary (Quaternion ℝ) := by
  change star x * x = 1 ∧ x * star x = 1
  simp [Quaternion.star_mul_self, Quaternion.self_mul_star,
    Quaternion.normSq_eq_norm_mul_self, hx]

theorem single_matrix {R : Type} [Ring R] (A : Matrix (Fin 1) (Fin 1) R) :
    A = Matrix.scalar (Fin 1) (A 0 0) := by
  apply Matrix.ext
  intro i j
  have hi : i = 0 := Subsingleton.elim i 0
  have hj : j = 0 := Subsingleton.elim j 0
  simp [Matrix.scalar_apply, hi, hj]

end BMSZ.Theory.Paper.JAMS.SplitCenter
