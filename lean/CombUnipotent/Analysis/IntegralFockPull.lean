import CombUnipotent.Analysis.IntegralFockModel
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Homogeneous compact actions from vacuum-twisted linear pullback -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock
open MvPolynomial
open scoped Classical
variable {ι : Type*} [Fintype ι] (q : Module.End ℂ (ι → ℂ))

def variablePull (i : ι) : Pol ι :=
  ∑ j, X j * C (q (fun k ↦ if j = k then 1 else 0) i)

theorem variable_degree (i : ι) : IsHomogeneous (variablePull q i) 1 := by
  apply IsHomogeneous.sum
  intro j _
  exact (isHomogeneous_X ℂ j).mul (isHomogeneous_C ι _)

theorem variable_eval (i : ι) (z : ι → ℂ) : eval z (variablePull q i) = q z i := by
  rw [LinearMap.pi_apply_eq_sum_univ q z]
  simp [variablePull,Finset.sum_apply]

theorem pull_eval (p : Pol ι) (z : ι → ℂ) :
    eval z (aeval (variablePull q) p) = eval (q z) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p r hp hr => rw [map_add,map_add,hp,hr,map_add]
  | mul_X p t hp => rw [map_mul,map_mul,hp,aeval_X,variable_eval,map_mul,eval_X]

variable {q} {u : Pol ι → Pol ι} {c : ℂ}

theorem pull_formula (h : ∀ (z : ι → ℂ) p, eval z (u p) = c * eval (q z) p) (p : Pol ι) :
    u p = C c * aeval (variablePull q) p := by
  apply MvPolynomial.funext
  intro z
  rw [h,map_mul,eval_C,pull_eval]

theorem degree_of_pull (h : ∀ (z : ι → ℂ) p, eval z (u p) = c * eval (q z) p) :
    Degree u := by
  intro d p
  rw [pull_formula h]
  apply (mem_homogeneousSubmodule _ _).mpr
  have he := ((mem_homogeneousSubmodule _ _).mp p.property).aeval
    (variablePull q) (variable_degree q)
  simpa only [one_mul,zero_add] using (isHomogeneous_C ι c).mul he

end BMSZ.Analysis.SectionTen.Moment.Fock
