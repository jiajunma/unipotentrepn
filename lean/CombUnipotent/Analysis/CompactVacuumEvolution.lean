import CombUnipotent.Analysis.CompactVacuumJacobi

/-! # Integrating the Weyl equation without prescribing a compact character -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.Two.Fock

open Heisenberg Real Finset

variable {l : ℕ}


/-- A matrix path in the inverse annihilation action and its Weyl evolution
on Schwartz vectors. Derivatives of the second path need only hold after
evaluation at each point. -/
structure Evolution (l : ℕ) where
  M : ℝ → Matrix (Fin l) (Fin l) ℂ
  A : ℝ → Matrix (Fin l) (Fin l) ℂ
  op : ℝ → Model l →ₗ[ℂ] Model l
  start : M 0 = 1
  initial : ∀ u, op 0 u = u
  invertible : ∀ t, (M t).det ≠ 0
  linear : ∀ t i j, HasDerivAt (fun s ↦ M s i j) ((A t * M t) i j) t
  quantum : ∀ t u x, HasDerivAt (fun s ↦ op s u x) (op t (weyl (A t) u) x) t

namespace Evolution
variable (E : Evolution l)

theorem vacuum_derivative (x : Coord l) (t : ℝ) :
    HasDerivAt (fun s ↦ E.op s (Vacuum.vector l) x)
      ((E.A t).trace / 2 * E.op t (Vacuum.vector l) x) t := by
  have h := E.quantum t (Vacuum.vector l) x
  rw [weyl_vacuum,map_smul,smul_apply,smul_eq_mul] at h
  exact h

theorem constant_ratio (x : Coord l) (t : ℝ) : HasDerivAt
    (fun s ↦ (E.op s (Vacuum.vector l) x)^2 / (E.M s).det) 0 t := by
  have h := ((E.vacuum_derivative x t).fun_pow 2).fun_div
    (jacobi (E.invertible t) (E.linear t)) (E.invertible t)
  convert h using 1
  norm_num
  ring

theorem pointwise (x : Coord l) (t : ℝ) :
    (E.op t (Vacuum.vector l) x)^2 = (Vacuum.vector l x)^2 * (E.M t).det := by
  have h := is_const_of_deriv_eq_zero (fun s ↦ (E.constant_ratio x s).differentiableAt)
    (fun s ↦ (E.constant_ratio x s).deriv) t 0
  simp only [E.initial,E.start,Matrix.det_one,div_one] at h
  exact (div_eq_iff (E.invertible t)).mp h

theorem eigenvalue (t : ℝ) (z : ℂ)
    (h : E.op t (Vacuum.vector l) = z • Vacuum.vector l) :
    z ^ 2 = (E.M t).det := by
  obtain ⟨x,hx⟩ : ∃ x, Vacuum.vector l x ≠ 0 := by
    by_contra! hn
    have he : Vacuum.vector l = 0 := by ext x; exact hn x
    have ht := Heisenberg.unit l
    simp [he,pairing] at ht
  have e := E.pointwise x t
  rw [h,smul_apply,smul_eq_mul,mul_pow,mul_comm (z^2)] at e
  exact mul_left_cancel₀ (pow_ne_zero 2 hx) e

end Evolution
end BMSZ.Analysis.Symplectic.Two.Fock
