import CombUnipotent.AC.GraphFlat

/-! # The graph cokernel is the balanced tensor product -/

noncomputable section

namespace BMSZ.AC.Graph
open MvPolynomial TensorProduct
open scoped TensorProduct Classical

variable (k ι : Type) [Field k]
variable (A M : Type) [CommRing A] [Algebra k A] [Algebra (MvPolynomial ι k) A]
  [IsScalarTower k (MvPolynomial ι k) A]
  [AddCommGroup M] [Module k M] [Module (MvPolynomial ι k) M] [IsScalarTower k (MvPolynomial ι k) M]

/-- The comparison is right exact even away from the flat locus. -/
def balance : A ⊗[k] M →ₗ[A] A ⊗[(MvPolynomial ι k)] M :=
  (AlgebraTensorModule.lTensor A A (augment k ι M)).comp
    (change k ι A M).symm.toLinearMap

theorem balance_tmul (a : A) (m : M) :
    balance k ι A M (a ⊗ₜ[k] m) = a ⊗ₜ[(MvPolynomial ι k)] m := by
  rw [balance,LinearMap.comp_apply,LinearEquiv.coe_coe,change,
    AlgebraTensorModule.cancelBaseChange_symm_tmul,AlgebraTensorModule.lTensor_tmul,
    augment_tmul,one_smul]

theorem balance_onto : Function.Surjective (balance k ι A M) :=
  (LinearMap.lTensor_surjective A (augment_onto k ι M)).comp (change k ι A M).symm.surjective

theorem balance_exact :
    Function.Exact (first (step k ι A M)) (balance k ι A M) := by
  apply Function.Exact.of_ladder_linearEquiv_of_exact
    (e₃ := LinearEquiv.refl A (A ⊗[(MvPolynomial ι k)] M))
    (first_transport _ _ _ (change_step k ι A M))
    (f₂₃ := AlgebraTensorModule.lTensor A A (augment k ι M))
  · apply LinearMap.ext
    intro x
    change balance k ι A M (change k ι A M x) = _
    rw [balance,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    rfl
  · exact lTensor_exact A (augment_exact k ι M) (augment_onto k ι M)

def cokernel :
    (A ⊗[k] M ⧸ LinearMap.range (first (step k ι A M))) ≃ₗ[A] A ⊗[(MvPolynomial ι k)] M :=
  Submodule.quotEquivOfEq _ _ (LinearMap.exact_iff.mp (balance_exact k ι A M)).symm ≪≫ₗ
    (balance k ι A M).quotKerEquivOfSurjective (balance_onto k ι A M)

theorem cokernel_tmul (a : A) (m : M) :
    cokernel k ι A M ((LinearMap.range (first (step k ι A M))).mkQ (a ⊗ₜ[k] m)) =
      a ⊗ₜ[(MvPolynomial ι k)] m := by
  exact balance_tmul k ι A M a m

end BMSZ.AC.Graph
