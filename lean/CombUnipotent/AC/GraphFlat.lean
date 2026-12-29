import CombUnipotent.AC.GraphTransport
import CombUnipotent.AC.GraphExact
import CombUnipotent.AC.GraphAugmentation

/-! # Degree one of the graph after flat base change -/

noncomputable section

namespace BMSZ.AC.Graph
open MvPolynomial TensorProduct
open scoped TensorProduct Classical

variable (k ι : Type) [Field k]
variable (A M : Type) [CommRing A] [Algebra k A] [Algebra (MvPolynomial ι k) A]
  [IsScalarTower k (MvPolynomial ι k) A]
  [AddCommGroup M] [Module k M] [Module (MvPolynomial ι k) M] [IsScalarTower k (MvPolynomial ι k) M]

/-- Identify the base change of the coefficient space with the tensor over k. -/
def change : A ⊗[(MvPolynomial ι k)] ((MvPolynomial ι k) ⊗[k] M) ≃ₗ[A] A ⊗[k] M :=
  AlgebraTensorModule.cancelBaseChange k (MvPolynomial ι k) A A M

theorem change_step (i : ι) (a : A) (u : (MvPolynomial ι k) ⊗[k] M) :
    step k ι A M i (change k ι A M (a ⊗ₜ[(MvPolynomial ι k)] u)) =
      change k ι A M (a ⊗ₜ[(MvPolynomial ι k)] step k ι (MvPolynomial ι k) M i u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp only [tmul_zero,map_zero]
  | add _ _ ha hb => simp only [map_add,tmul_add,ha,hb]
  | tmul r m =>
    simp only [change,AlgebraTensorModule.cancelBaseChange_tmul,step_tmul,
      tmul_sub,map_sub,smul_eq_mul,mul_smul]

/-- Exactness of the graph complex in degree one. Flatness is required
of the coordinate algebra, never of the coefficient module. -/
theorem flat_exact [Module.Flat (MvPolynomial ι k) A] :
    Function.Exact (second (step k ι A M)) (first (step k ι A M)) :=
  flat_transport _ _ _ (change_step k ι A M) (first_exact k ι M)

end BMSZ.AC.Graph
