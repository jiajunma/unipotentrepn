import CombUnipotent.Howe.JointDarboux

/-!
# The polynomial operators in paired symplectic coordinates

The two halves act by multiplication and differentiation.
Record their commutators against a general letter.
-/

noncomputable section
namespace BMSZ.Howe.JointTest
open Module MvPolynomial Finset
open scoped Classical ComplexConjugate

open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer
open Analysis.SectionTen.Moment Fock
open Complex (I)
variable {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℂ E]
  {H : ClassicalSpace E}
variable (b : Darboux H ι)

def letters : E →ₗ[ℂ] Module.End ℂ (Poly ι) :=
  (∑ i, (up b i).smulRight (LinearMap.mul ℂ (Poly ι) (X i))) +
  ∑ i, (down b i).smulRight (pderiv i).toLinearMap

theorem letters_apply (x : E) (p : Poly ι) :
    letters b x p = (∑ i, up b i x • (X i * p)) + ∑ i, down b i x • pderiv i p := by
  simp only [letters,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smulRight_apply,
    LinearMap.smul_apply]
  rfl

theorem letters_e (i : ι) (p : Poly ι) : letters b (b.e i) p = X i * p := by
  simp [letters_apply,up_e,down_e]

theorem letters_f (i : ι) (p : Poly ι) : letters b (b.f i) p = pderiv i p := by
  simp [letters_apply,up_f,down_f]

theorem letter_e_comm (x : E) (i : ι) (p : Poly ι) :
    letters b x (X i * p) = X i * letters b x p + down b i x • p := by
  have hd (j : ι) : pderiv j (X i * p) =
      X i * pderiv j p + if i = j then p else 0 := by
    rw [pderiv_mul]
    by_cases h : i = j
    · simp [h,add_comm]
    simp [h]
  simp only [letters_apply,hd,smul_add,sum_add_distrib,mul_add,mul_sum,mul_smul_comm,
    mul_left_comm (X i),smul_ite,smul_zero,sum_ite_eq,mem_univ,ite_true]
  abel

theorem letter_f_comm (x : E) (i : ι) (p : Poly ι) :
    pderiv i (letters b x p) = letters b x (pderiv i p) + up b i x • p := by
  have hd (j : ι) : pderiv i (X j * p) =
      X j * pderiv i p + if j = i then p else 0 := by
    rw [pderiv_mul]
    by_cases h : j = i
    · simp [h,add_comm]
    simp [h]
  simp only [letters_apply,map_add,map_sum,Derivation.map_smul,hd,smul_add,sum_add_distrib,
    smul_ite,smul_zero,sum_ite_eq',mem_univ,ite_true,pderiv_comm i]
  abel

end BMSZ.Howe.JointTest
