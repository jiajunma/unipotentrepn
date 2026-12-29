import Mathlib.Tactic.Abel
import CombUnipotent.AC.GraphRelations
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.BilinearMap

/-! # Graph operators on the tensor over the ground field -/

noncomputable section

namespace BMSZ.AC.Graph
open MvPolynomial TensorProduct
open scoped TensorProduct Classical

variable (k ι : Type) [Field k]
variable (A M : Type) [CommRing A] [Algebra k A] [Algebra (MvPolynomial ι k) A]
  [IsScalarTower k (MvPolynomial ι k) A]
  [AddCommGroup M] [Module k M] [Module (MvPolynomial ι k) M] [IsScalarTower k (MvPolynomial ι k) M]

/-- The operator acts by the source variable minus the moment coordinate. -/
def step (i : ι) : Module.End A (A ⊗[k] M) :=
  AlgebraTensorModule.map (LinearMap.id : A →ₗ[A] A)
    ((LinearMap.lsmul (MvPolynomial ι k) M (X i)).restrictScalars k) -
  algebraMap (MvPolynomial ι k) A (X i) • LinearMap.id

theorem step_tmul (i : ι) (a : A) (m : M) :
    step k ι A M i (a ⊗ₜ[k] m) =
      a ⊗ₜ[k] ((X i : (MvPolynomial ι k)) • m) - ((X i : (MvPolynomial ι k)) • a) ⊗ₜ[k] m := by
  rw [Algebra.smul_def]
  rfl

theorem step_commute (i j : ι) : Commute (step k ι A M i) (step k ι A M j) := by
  apply LinearMap.ext
  intro z
  change step k ι A M i (step k ι A M j z) = step k ι A M j (step k ι A M i z)
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add _ _ h g => simp only [map_add,h,g]
  | tmul a m =>
    simp only [step_tmul,map_sub]
    rw [smul_comm (X i : (MvPolynomial ι k)) (X j) m,smul_comm (X i : (MvPolynomial ι k)) (X j) a]
    abel

theorem step_complex (z : ι × ι →₀ A ⊗[k] M) :
    first (step k ι A M) (second (step k ι A M) z) = 0 :=
  complex _ (step_commute k ι A M) z

end BMSZ.AC.Graph
