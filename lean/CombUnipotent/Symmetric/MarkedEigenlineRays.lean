import CombUnipotent.Symmetric.MarkedEigenlineCoordinates
import CombUnipotent.Symmetric.MarkedEigenlineScalar
import CombUnipotent.Symmetric.MarkedAxisPeriod

/-! # A single vector on every coordinate exponential -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module _root_.BMSZ.Counting.Symmetric.Marked.Frame

variable {U : Type} [AddCommGroup U] [Module ℂ U] {n : ℕ}
  (ρ : Representation ℂ (Fin n → ℂˣ) U) (i : Fin n) (D : End ℂ U)
  (hd : ∀ v (L : Dual ℂ U), HasDerivAt
    (fun t : ℂ ↦ L (ρ (coordRay i t) v)) (L (D v)) 0)

include hd in
theorem ray_eigen_forward (v : U) (w : Fin n → ℤ)
    (he : ∀ t, ρ (coordRay i t) v = monomial w (coordRay i t) • v) :
    D v = (w i : ℂ) • v := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro L
  rw [map_sub, map_smul, smul_eq_mul]
  apply sub_eq_zero.mpr
  apply monomial_coefficient_deriv w i _ _ _ (hd v L)
  intro t
  rw [he t, map_smul, smul_eq_mul]

include hd in
theorem ray_eigen_coefficient (v : U) (u : ℂ) (he : D v = u • v)
    (L : Dual ℂ U) (t : ℂ) :
    L (ρ (coordRay i t) v) = Complex.exp (t * u) * L v := by
  let f := fun z : ℂ ↦ L (ρ (coordRay i z) v)
  have hf (z : ℂ) : HasDerivAt f (f z * u) z := by
    have h := coefficient_translate ρ (coordRay i) (coordRay_add i) D hd v L z
    rw [he, map_smul, map_smul, smul_eq_mul, mul_comm u] at h
    exact h
  have hz : f 0 = L v := by
    unfold f
    rw [coordRay_unit i Complex.exp_zero, map_one]
    rfl
  change f t = _
  rw [complex_exp_initial f u hf t, hz]

include hd in
theorem ray_eigen_reverse (v : U) (w : Fin n → ℤ) (he : D v = (w i : ℂ) • v)
    (t : ℂ) : ρ (coordRay i t) v = monomial w (coordRay i t) • v := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro L
  rw [map_sub, map_smul, smul_eq_mul, monomial_axis,
    ray_eigen_coefficient ρ i D hd v _ he L t, sub_self]

theorem torus_of_coordinate_eigen (v : U) (w : Fin n → ℤ)
    (he : ∀ i t, ρ (coordRay i t) v = monomial w (coordRay i t) • v)
    (z : Fin n → ℂˣ) : ρ z v = monomial w z • v := by
  have h := line_finset_action ρ v (monomial w)
    (fun i ↦ coordRay i (Complex.log (z i : ℂ)))
    (fun i ↦ he i _) Finset.univ
  rw [coordRay_decomposition] at h
  exact h

end BMSZ.Counting.Symmetric.Marked.Cartan
