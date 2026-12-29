import CombUnipotent.AC.GraphExtension
import CombUnipotent.AC.GraphVertical

/-! # Exactness in degree one on the universal polynomial graph -/

noncomputable section

namespace BMSZ.AC.Graph
open MvPolynomial TensorProduct
open scoped TensorProduct Classical

variable (k ι : Type) [Field k] (M : Type) [AddCommGroup M] [Module k M]
  [Module (MvPolynomial ι k) M] [IsScalarTower k (MvPolynomial ι k) M]

variable (T : (MvPolynomial ι k) →ₐ[k] Module.End k (M × Pairs k ι M))

/-- Take the second component after applying the polynomial operator. -/
def difference : (MvPolynomial ι k) ⊗[k] M →ₗ[k] Pairs k ι M :=
  TensorProduct.lift
    { toFun := fun r ↦
        (LinearMap.snd k M (Pairs k ι M)).comp
          ((T r).comp (LinearMap.inl k M (Pairs k ι M)))
      map_add' := by
        intro p r
        ext x
        rw [map_add]
        rfl
      map_smul' := by
        intro c p
        ext x
        rw [map_smul]
        rfl }

theorem difference_tmul (r : (MvPolynomial ι k)) (m : M) :
    difference k ι M T (r ⊗ₜ[k] m) = (T r (m,0)).2 := rfl

theorem difference_step (hT : ∀ i, T (X i) = triangular k ι M i)
    (i : ι) (u : (MvPolynomial ι k) ⊗[k] M) :
    difference k ι M T (step k ι (MvPolynomial ι k) M i u) =
      -pair (step k ι (MvPolynomial ι k) M) i u := by
  have hv : ∀ j (q : Pairs k ι M), T (X j) (0,q) = (0,(X j : (MvPolynomial ι k)) • q) := by
    intro j q
    rw [hT,triangular_apply,smul_zero,map_zero,zero_add]
  induction u using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,map_zero,neg_zero]
  | add _ _ h g => rw [map_add,map_add,h,g,map_add,neg_add]
  | tmul r m =>
    rw [step_tmul,map_sub,difference_tmul,difference_tmul,smul_eq_mul,insert_smul]
    apply extension_difference T (vertical_eval T hv)
    rw [hT,triangular_apply,smul_zero,add_zero]

/-- No finiteness or reduced-support assumption on the polynomial module. -/
theorem first_exact :
    Function.Exact (second (step k ι (MvPolynomial ι k) M))
      (first (step k ι (MvPolynomial ι k) M)) := by
  obtain ⟨B,hB⟩ := commuting_eval _ (triangular_commute k ι M)
  exact exact_of_difference _ (step_commute k ι (MvPolynomial ι k) M)
    (difference k ι M B).toAddMonoidHom (difference_step k ι M B hB)

end BMSZ.AC.Graph
