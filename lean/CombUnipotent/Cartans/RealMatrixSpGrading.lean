import CombUnipotent.Cartans.RealMatrixSpData

/-! # Recovering L from the anti-linear operators J and K -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Standard
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData
variable {I : Type}

namespace Data
variable (D : Data I)

def L : Module.End ℂ (Vec I) := (D.ε*D.d) • (D.J.comp D.K)

theorem L_apply (x : Vec I) : D.L x = (D.ε*D.d) • D.J (D.K x) := rfl

theorem JL (x : Vec I) : D.J (D.L x) = D.K x := by
  rw [D.L_apply,map_smulₛₗ,map_mul,D.ε_conj,D.d_conj,D.J_sq,smul_smul,D.sign_sq,one_smul]

theorem LJ (x : Vec I) : D.L (D.J x) = D.K x := by
  rw [D.L_apply,← D.JK,D.J_sq,smul_smul,D.sign_sq,one_smul]

theorem KL (x : Vec I) : D.K (D.L x) = D.d • D.J x := by
  rw [D.L_apply,map_smulₛₗ,map_mul,D.ε_conj,D.d_conj,← D.JK,D.K_sq,map_smulₛₗ,D.ε_conj,
    smul_smul,mul_right_comm,D.ε_sq,one_mul]

theorem L_sq (x : Vec I) : D.L (D.L x) = D.d • x := by
  rw [D.L_apply,D.KL,map_smulₛₗ,D.d_conj,D.J_sq,smul_smul,smul_smul,
    mul_right_comm,D.sign_sq,one_mul]

theorem L_pair (x : Vec I) (i : I) :
    D.L x (D.pair (D.bar i)) = (D.ε*D.d * D.j (D.pair i) * D.k i) * x i := by
  rw [D.L_apply,Pi.smul_apply,← D.commute,D.J_bar,D.K_pair,map_mul,D.k_conj,Complex.conj_conj]
  simp [mul_assoc]
end Data

end BMSZ.Counting.RealMatrix.Standard
