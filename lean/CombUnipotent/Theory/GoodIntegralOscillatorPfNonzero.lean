import CombUnipotent.Theory.GoodIntegralOscillatorPfSign

/-! # Nonvanishing by evaluation at the block skew form -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew.Pf
open Equiv Equiv.Perm

variable {ι α : Type} [Fintype ι] [Fintype α]

def special (x : Slot ι) : ℂ := if Pivot x then 1 else 0

omit [Fintype ι] in
theorem evaluate (e : α ↪ ι) (σ : Perm (Point α)) :
    eval special (C (eps σ) * term (lift e ∘ σ)) =
      if ∀ i, Pivot (lift e (σ (i,false)),lift e (σ (i,true))) then 1 else 0 := by
  rw [map_mul,eval_C,term,map_prod]
  simp only [factor,eval_X,Function.comp_apply]
  split
  · rename_i h
    rw [sign_one e σ h,one_mul]
    exact Finset.prod_eq_one (fun i _ ↦ ite_eq_left (h i))
  rename_i h
  obtain ⟨i,hi⟩ := not_forall.mp h
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (show
    special (lift e (σ (i,false)),lift e (σ (i,true))) = 0 from ite_eq_right hi),mul_zero]

omit [Fintype ι] in
theorem nonzero (e : α ↪ ι) : raw (lift e) ≠ 0 := by
  have h : 0 < (eval special (raw (lift e))).re := by
    rw [raw,map_sum,Complex.re_sum]
    simp_rw [evaluate]
    apply Finset.sum_pos'
    · intro σ _
      split <;> simp
    refine ⟨1,Finset.mem_univ _,?_⟩
    have he (i : α) : Pivot (lift e (i,false),lift e (i,true)) := ⟨rfl,rfl,rfl⟩
    simp [he]
  intro hz
  rw [hz,map_zero,Complex.zero_re] at h
  exact lt_irrefl _ h

end Skew.Pf
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
