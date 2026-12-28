import CombUnipotent.Theory.GoodIntegralOscillatorPfMultilinear

/-! # Congruence covariance of the normalized full Pfaffian -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate Matrix
namespace OscillatorChoice.Rallis.Fischer
namespace Skew.Pf

variable {n : ℕ}
variable (Z : Square n)

def flatten (j : Slot (Fin n)) := Z j.1 j.2

theorem congruence_entry (M : Square n) (i j : Point (Fin n)) :
    Mᵀ i ⬝ᵥ Z *ᵥ Mᵀ j = (Mᵀ * Z * M) i j := by
  rw [Matrix.dotProduct_mulVec]
  rfl

theorem at_multilinear (M : Square n) (σ : Equiv.Perm (Point (Fin n))) :
    multi Z (fun i ↦ Mᵀ (σ i)) =
      eval (flatten (Mᵀ * Z * M)) (term (lift (inclusion (le_refl n)) ∘ σ)) := by
  change product Z _ = _
  rw [product,term,map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [bilinear,congruence_entry,factor,eval_X]
  rfl

def signed {ι α : Type} [Fintype α] [DecidableEq (Point α)] (v : Point α → ι) : Entries ι :=
  ∑ σ : Equiv.Perm (Point α), C (eps σ) * term (v ∘ σ)

theorem raw_signed {ι α : Type} [Fintype α] (v : Point α → ι) :
    ∀ d : DecidableEq (Point α), raw v = @signed ι α _ d v := by
  have he : raw v = signed v := by rfl
  let d' : DecidableEq (Point α) := inferInstance
  intro d
  rw [Subsingleton.elim d d']
  exact he

theorem at_volume (M : Square n) :
    volume Z (fun i ↦ Mᵀ i) = eval (flatten (Mᵀ * Z * M)) (minor n n) := by
  rw [volume,MultilinearMap.alternatization_apply,formula le_rfl,
    raw_signed _ (inferInstance : DecidableEq (Point (Fin n))),signed,map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [MultilinearMap.domDomCongr_apply,at_multilinear,map_mul,eval_C,Units.smul_def,zsmul_eq_mul]
  rfl

theorem at_identity :
    volume Z (Pi.basisFun ℂ (Point (Fin n))) = eval (flatten Z) (minor n n) := by
  have he : ⇑(Pi.basisFun ℂ (Point (Fin n))) = fun i ↦ (1 : Square n)ᵀ i := by
    funext i j
    simp [Pi.basisFun_apply,Matrix.one_apply,Pi.single_apply]
  rw [he,at_volume,Matrix.transpose_one,one_mul,mul_one]

theorem minor_congruence (M : Square n) :
    eval (flatten (Mᵀ * Z * M)) (minor n n) = M.det * eval (flatten Z) (minor n n) := by
  rw [← at_volume,AlternatingMap.eq_smul_basis_det (Pi.basisFun ℂ (Point (Fin n))) (volume Z),
    Pi.basisFun_det,smul_apply,at_identity,smul_eq_mul,mul_comm]
  exact congrArg (· * _) (Matrix.det_transpose M)

theorem covariance (M : Square n) :
    eval (flatten (Mᵀ * Z * M)) (principalPfaffian n n) =
      M.det * eval (flatten Z) (principalPfaffian n n) := by
  simp only [principalPfaffian,smul_eq_C_mul,map_mul,eval_C,minor_congruence]
  ring

end Skew.Pf
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
