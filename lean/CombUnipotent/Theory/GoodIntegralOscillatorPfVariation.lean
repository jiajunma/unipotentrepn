import CombUnipotent.Theory.GoodIntegralOscillatorPfAlternant

/-! # Expanding one partial derivative in the alternant -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew.Pf
open Equiv Equiv.Perm

variable {ι α : Type} [Fintype ι] [Fintype α]

omit [Fintype ι] in
theorem variation (v : Point α → ι) (x : ι × ι) :
    pderiv x (raw v) = ∑ i : α, ∑ σ : Perm (Point α),
      C (eps σ) * (pderiv x (factor (v ∘ σ) i) *
        ∏ j ∈ Finset.univ.erase i, factor (v ∘ σ) j) := by
  rw [raw,map_sum,Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [pderiv_C_mul,term,product_rule (pderiv x) pderiv_one
    (fun _ _ ↦ pderiv_mul),Finset.mul_sum]

omit [Fintype ι] in
theorem support {v : Point α → ι} {t : ι} (h : ∀ x, v x ≠ t) (u : ι) :
    pderiv (t,u) (raw v) = 0 ∧ pderiv (u,t) (raw v) = 0 := by
  have hw (σ : Perm (Point α)) (i : α) :
      pderiv (t,u) (factor (v ∘ σ) i) = 0 ∧ pderiv (u,t) (factor (v ∘ σ) i) = 0 :=
    ⟨pderiv_X_of_ne (fun e ↦ h _ (congrArg Prod.fst e)),
      pderiv_X_of_ne (fun e ↦ h _ (congrArg Prod.snd e))⟩
  rw [variation,variation]
  simp only [fun σ i ↦ (hw σ i).1,fun σ i ↦ (hw σ i).2,zero_mul,mul_zero,
    Finset.sum_const_zero,and_self]

omit [Fintype α] [Fintype ι] in
theorem antisymmetric (r t a b : ι) :
    pderiv (r,t) (X (a,b) : Entries ι) + pderiv (t,r) (X (a,b) : Entries ι) =
      pderiv (r,t) (X (b,a) : Entries ι) + pderiv (t,r) (X (b,a) : Entries ι) := by
  simp only [pderiv_X,Pi.single_apply,Prod.mk.injEq]
  simp only [and_comm,add_comm]

end Skew.Pf
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
