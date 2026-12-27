import CombUnipotent.Cartans.RealMatrixSpQuotient

/-! # A single tensor formula for skew endomorphisms of either type -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Standard.Data
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData LinearMap.BilinForm
variable {I : Type} (D : Data I) [Fintype I]

/-- The symmetric or alternating tensor mapping two vectors to the
Lie algebra of the isometry group. -/
def tensor (x y : Vec I) : Module.End ℂ (Vec I) :=
  (D.B x).smulRight y - D.ε • (D.B y).smulRight x

theorem tensor_apply (x y z : Vec I) :
    D.tensor x y z = D.B x z • y - D.ε • D.B y z • x := rfl

theorem tensor_mem (x y : Vec I) : D.tensor x y ∈ D.space.g := by
  intro u v
  change D.B (D.tensor x y u) v + D.B u (D.tensor x y v) = 0
  rw [D.B_swap (D.tensor x y v) u,tensor_apply,tensor_apply]
  simp only [sub_left,smul_left]
  linear_combination -(D.B y v * D.B x u) * D.ε_sq

theorem tensor_flip (x y : Vec I) : D.tensor y x = -D.ε • D.tensor x y := by
  apply LinearMap.ext
  intro z
  rw [LinearMap.smul_apply,tensor_apply,tensor_apply,neg_smul,smul_sub,smul_smul D.ε D.ε,D.ε_sq,one_smul,neg_sub]

theorem tensor_smul (a b : ℂ) (x y : Vec I) :
    D.tensor (a • x) (b • y) = (a*b) • D.tensor x y := by
  apply LinearMap.ext
  intro z
  simp only [tensor_apply,smul_left,LinearMap.smul_apply,smul_sub,smul_smul]
  congr 2 <;> ring

theorem theta_L (T : Module.End ℂ (Vec I)) (z : Vec I) :
    D.space.theta T (D.L z) = D.L (T z) := by
  change D.space.theta T (D.space.L z) = D.space.L (T z)
  rw [D.space.L_eq_phase_S,map_smul,D.space.theta_apply,D.space.S_sq,D.space.L_eq_phase_S]

theorem tensor_theta (x y : Vec I) :
    D.space.theta (D.tensor x y) = D.tensor (D.L x) (D.L y) := by
  apply LinearMap.ext
  intro z
  have hz : D.L (D.d • D.L z) = z := by rw [map_smul,D.L_sq,smul_smul,D.d_sq,one_smul]
  rw [← hz,theta_L,tensor_apply,tensor_apply,D.B_L,D.B_L,map_sub]
  simp only [map_smul]

end BMSZ.Counting.RealMatrix.Standard.Data
