import CombUnipotent.Unitary.Opposition
import CombUnipotent.Unitary.Read

/-! # Opposition computed from powers of the negative matrix -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {Q : Hermitian V} {R : Hermitian W} {T : Module.End ℂ V} {N : Module.End ℂ W}

theorem index_of_values {P : Hermitian V} (c d : ℝ)
    (he : ∀ x, c * Q.val x = d * P.val x) (U : Submodule ℂ V) :
    Q.index c U = P.index d U := by
  have hd : Q.Definite c = P.Definite d := by
    funext S
    simp only [Hermitian.Definite,he]
  unfold Hermitian.index
  rw [hd]

theorem columns_neg {xs : DualPart} (hc : HasColumns T xs) : HasColumns (-T) xs := by
  intro j
  rw [← hc,powerRank,powerRank]
  by_cases hj : Even j
  · rw [hj.neg_pow]
  · rw [(Nat.not_even_iff_odd.mp hj).neg_pow,range_neg]

namespace Adjoint
variable (X : Adjoint Q T)

theorem neg (X : Adjoint Q T) : Adjoint Q (-T) where
  nonsingular := X.nonsingular
  adj x y := by
    simpa [Q.smul,Q.smul_right,X.adj] using
      show Q.B ((-1 : ℂ) • T x) y = Q.B x ((-1 : ℂ) • T y) by
        rw [Q.smul,Q.smul_right,X.adj,map_neg,map_one]

theorem neg_total (j : ℕ) :
    X.neg.total j = if j%2 = 0 then X.total j else (X.total j).swap := by
  by_cases hj : j%2 = 0
  · have he : X.neg.form j = X.form j := by
      unfold form
      congr 1
      funext x y
      rw [(Nat.even_iff.mpr hj).neg_pow]
    rw [ite_eq_left hj,total,total,he]
  · have he (x : V) : (X.neg.form j).val x = -(X.form j).val x := by
      rw [Hermitian.val,Hermitian.val,form_apply,form_apply,
        (Nat.odd_iff.mpr (by omega : j%2 = 1)).neg_pow,LinearMap.neg_apply,
        ← neg_one_smul ℂ,Q.smul,neg_one_mul,Complex.neg_re]
    rw [ite_eq_right hj]
    exact Prod.ext (index_of_values 1 (-1) (fun x ↦ by rw [he];ring) ⊤)
      (index_of_values (-1) 1 (fun x ↦ by rw [he];ring) ⊤)

theorem neg_read [FiniteDimensional ℂ V] {xs : DualPart} (hc : HasColumns T xs) :
    X.neg.read xs.length = oppose (X.read xs.length) := by
  apply powers_ext
  · rw [oppose_cols,X.shape hc,X.neg.shape (columns_neg hc)]
  intro j
  rw [oppose_powers,X.neg.read_power (columns_neg hc).kill,X.read_power hc.kill,X.neg_total]

end Adjoint

end BMSZ.TypeA.Induction
