import CombUnipotent.Theory.GoodIntegralOscillatorMotionDual
import Mathlib.LinearAlgebra.UnitaryGroup

/-! # Permutation matrices on alternating polynomial coordinates -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer
namespace Motion

variable {ι : Type} [Fintype ι]
open Skew

open scoped Matrix
variable [DecidableEq ι] (σ : Equiv.Perm ι)

def perm : Matrix ι ι ℂ := Matrix.of fun i j ↦ if i = σ j then 1 else 0

theorem perm_unitary : perm σ ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (perm σ)ᴴ * perm σ = 1
  apply Matrix.ext
  intro i j
  simp [Matrix.mul_apply,Matrix.one_apply,perm,mul_ite]
  simp only [eq_comm (a := j)]

def transport := apply (tensor (perm σ))

theorem transport_X (i j : ι) : transport σ (X (i,j)) = X (σ i,σ j) := by
  change apply (tensor (perm σ)) _ = _
  rw [apply,aeval_X]
  simp [coordinate,tensor,perm,Fintype.sum_prod_type,ite_smul]

theorem transport_partial (i j : ι) (p : Entries ι) :
    pderiv (σ i,σ j) (transport σ p) = transport σ (pderiv (i,j) p) := by
  rw [transport,chain]
  simp [tensor,perm,Fintype.sum_prod_type,ite_smul]

theorem transport_field (i j : ι) (p : Entries ι) :
    field (row (σ i) (σ j)) (transport σ p) = transport σ (field (row i j) p) := by
  rw [field_row,field_row,map_add,map_sum,map_sum]
  congr 1
  · rw [← Equiv.sum_comp σ]
    simp only [transport_partial,map_mul,transport_X]
  rw [← Equiv.sum_comp σ]
  simp only [transport_partial,map_mul,transport_X]

theorem backwards (p : Entries ι) : transport σ.symm (transport σ p) = p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [transport,apply]
  | add p q hp hq => rw [map_add,map_add,hp,hq]
  | mul_X p j hp =>
    rcases j with ⟨r,t⟩
    rw [map_mul,transport_X,map_mul,transport_X,hp,σ.symm_apply_apply,σ.symm_apply_apply]

end Motion
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
