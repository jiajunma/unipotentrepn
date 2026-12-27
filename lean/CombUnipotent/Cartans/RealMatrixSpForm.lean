import CombUnipotent.Cartans.RealMatrixSpGrading

/-! # The invariant bilinear form in the normalized paired basis -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Standard
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData
variable {I : Type}

namespace Data
variable (D : Data I)

variable [Fintype I]
def B : LinearMap.BilinForm ℂ (Vec I) :=
  LinearMap.mk₂ ℂ (fun x y ↦ ∑ i, D.d * D.k i * x i * y (D.pair i))
    (by intros; simp [mul_add,add_mul,sum_add_distrib])
    (by intros; simp only [Pi.smul_apply,smul_eq_mul,mul_sum]; apply sum_congr rfl; intros; ring)
    (by intros; simp [mul_add,sum_add_distrib])
    (by intros; simp only [Pi.smul_apply,smul_eq_mul,mul_sum]; apply sum_congr rfl; intros; ring)

theorem B_apply (x y : Vec I) :
    D.B x y = ∑ i, D.d * D.k i * x i * y (D.pair i) := rfl


theorem B_swap (x y : Vec I) : D.B y x = D.ε * D.B x y := by
  rw [B_apply,B_apply,← Equiv.sum_comp D.pair,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [D.pair_sq,D.k_pair]
  ring

theorem B_J (x y : Vec I) : D.B (D.J x) (D.J y) = conj (D.B x y) := by
  rw [B_apply,← Equiv.sum_comp D.bar,B_apply,map_sum]
  apply sum_congr rfl
  intro i _
  rw [D.J_bar,← D.commute,D.J_bar]
  simp only [map_mul,D.d_conj,D.k_conj]
  linear_combination D.d * conj (x i) * conj (y (D.pair i)) * D.j_product i

theorem B_K (x y : Vec I) : D.B (D.K x) (D.K y) = conj (D.B x y) := by
  rw [B_apply,← Equiv.sum_comp D.pair,B_apply,map_sum]
  apply sum_congr rfl
  intro i _
  rw [D.K_pair,D.K_pair]
  simp only [map_mul,D.d_conj,D.k_conj]
  linear_combination D.d * D.k i * conj (x i) * conj (y (D.pair i)) * D.k_sq (D.pair i)

theorem B_L (x y : Vec I) : D.B (D.L x) (D.L y) = D.B x y := by
  rw [D.L_apply,D.L_apply,LinearMap.BilinForm.smul_left,LinearMap.BilinForm.smul_right,
    ← mul_assoc,D.sign_sq,one_mul,D.B_J,D.B_K,Complex.conj_conj]

theorem hermitian_K (x y : Vec I) :
    D.B x (D.K y) = D.d * ∑ i, x i * conj (y i) := by
  rw [D.B_apply,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [D.K_pair]
  linear_combination D.d * x i * conj (y i) * D.k_sq i

theorem hermitian (x y : Vec I) :
    D.B (D.L x) (D.J y) = ∑ i, x i * conj (y i) := by
  rw [D.L_apply,LinearMap.BilinForm.smul_left,D.B_J,D.B_swap,D.hermitian_K]
  simp only [map_mul,D.ε_conj,D.d_conj,map_sum,Complex.conj_conj]
  rw [← mul_assoc D.ε D.d,← mul_assoc,D.sign_sq,one_mul]
  apply sum_congr rfl
  intro i _
  exact mul_comm _ _
end Data

end BMSZ.Counting.RealMatrix.Standard
