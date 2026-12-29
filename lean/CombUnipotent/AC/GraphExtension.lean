import CombUnipotent.AC.GraphOperators
import CombUnipotent.AC.GraphEvaluation

/-! # The triangular extension by the module of pair classes -/

noncomputable section

namespace BMSZ.AC.Graph
open MvPolynomial TensorProduct
open scoped TensorProduct Classical

variable (k ι : Type) [Field k] (M : Type) [AddCommGroup M] [Module k M]
  [Module (MvPolynomial ι k) M] [IsScalarTower k (MvPolynomial ι k) M]

abbrev Pairs := Relations (step k ι (MvPolynomial ι k) M)

/-- Insert the constant coefficient of a vector in the indicated summand. -/
def insert (i : ι) : M →ₗ[k] Pairs k ι M :=
  ((pair (step k ι (MvPolynomial ι k) M) i).restrictScalars k).comp
    (TensorProduct.mk k (MvPolynomial ι k) M 1)

theorem insert_smul (i : ι) (p : (MvPolynomial ι k)) (m : M) :
    pair (step k ι (MvPolynomial ι k) M) i (p ⊗ₜ[k] m) = p • insert k ι M i m := by
  change _ = p • pair _ i ((1 : (MvPolynomial ι k)) ⊗ₜ[k] m)
  rw [← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]

theorem insert_difference (i j : ι) (m : M) :
    insert k ι M i ((X j : (MvPolynomial ι k)) • m) -
      (X j : (MvPolynomial ι k)) • insert k ι M i m =
    insert k ι M j ((X i : (MvPolynomial ι k)) • m) -
      (X i : (MvPolynomial ι k)) • insert k ι M j m := by
  have e := pair_relation (step k ι (MvPolynomial ι k) M) i j ((1 : (MvPolynomial ι k)) ⊗ₜ[k] m)
  rw [step_tmul,step_tmul,smul_eq_mul,smul_eq_mul,mul_one,mul_one,map_sub,map_sub,
    insert_smul k ι M i (X j),insert_smul k ι M j (X i)] at e
  exact e

def triangular (i : ι) : Module.End k (M × Pairs k ι M) :=
  let f := LinearMap.fst k M (Pairs k ι M)
  let g := LinearMap.snd k M (Pairs k ι M)
  ((X i : (MvPolynomial ι k)) • f).prod ((insert k ι M i).comp f + (X i : (MvPolynomial ι k)) • g)

theorem triangular_apply (i : ι) (m : M) (q : Pairs k ι M) :
    triangular k ι M i (m,q) =
      ((X i : (MvPolynomial ι k)) • m,insert k ι M i m + (X i : (MvPolynomial ι k)) • q) := rfl

theorem triangular_commute (i j : ι) :
    Commute (triangular k ι M i) (triangular k ι M j) := by
  apply LinearMap.ext
  rintro ⟨m,q⟩
  rw [Module.End.mul_apply,Module.End.mul_apply,triangular_apply,triangular_apply,
    triangular_apply,triangular_apply]
  apply Prod.ext
  · exact smul_comm (X i : (MvPolynomial ι k)) (X j : (MvPolynomial ι k)) m
  · simp only [smul_add,← add_assoc]
    rw [smul_comm (X i : (MvPolynomial ι k)) (X j) q]
    exact congrArg (· + _) (sub_eq_sub_iff_add_eq_add.mp (insert_difference k ι M i j m))

end BMSZ.AC.Graph
