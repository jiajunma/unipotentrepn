import CombUnipotent.Analysis.IntegralFockDualPair

/-! # Intertwining the Heisenberg action with vacuum-twisted linear pullbacks -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock
open Module MvPolynomial Finset
open scoped Classical TensorProduct

variable {ι : Type*}

open BMSZ.ClassicalSpace
open Complex (I)
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}

variable [Fintype ι]

theorem direction_eval (p : Pol ι) (z x : ι → ℂ) :
    HasDerivAt (fun t : ℂ ↦ eval (z + t • x) p)
      (∑ i, x i * eval z (pderiv i p)) 0 := by
  have hx (j : ι) :
      HasDerivAt (fun t : ℂ ↦ eval (z + t • x) (X j))
        (∑ i, x i * eval z (pderiv i (X j))) 0 := by
    simp only [eval_X,Pi.add_apply,Pi.smul_apply,smul_eq_mul,pderiv_X,Pi.single_apply,
      apply_ite,map_one,map_zero,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true]
    simpa using ((hasDerivAt_id' (0:ℂ)).mul_const (x j)).const_add (z j)
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C,pderiv_C,map_zero,mul_zero,sum_const_zero]; exact hasDerivAt_const _ _
  | add p q hp hq => simp only [map_add,mul_add,sum_add_distrib]; exact hp.add hq
  | mul_X p j hp =>
    simp only [map_mul,pderiv_mul,map_add,mul_add,sum_add_distrib]
    have ht := hp.mul (hx j)
    simp only [zero_smul,add_zero,Pi.mul_def,eval_X,Finset.sum_mul,Finset.mul_sum,
      mul_assoc] at ht
    convert ht using 1
    · simp only [eval_X]
    apply congrArg₂ (· + ·)
    · exact sum_congr rfl fun i _ ↦ by rw [eval_X]
    exact sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

namespace Oscillator

variable [FiniteDimensional ℂ W] (R : Oscillator P Q β)

theorem lower_deriv (p : Pol ι) (z x : ι → ℂ) :
    HasDerivAt (fun t : ℂ ↦ R.c * eval (z + t • x) p) (eval z (R.op (β x) p)) 0 := by
  rw [R.lower,map_sum]
  simp only [← C_mul',map_mul,eval_C,mul_assoc,← Finset.mul_sum]
  exact (direction_eval p z x).const_mul _

variable {A : Module.End ℂ (Pol ι)} {q : Module.End ℂ (ι → ℂ)} {c : ℂ}
  (ha : ∀ z p, eval z (A p) = c * eval (q z) p)
  {g : (W →ₗ[ℂ] V) ≃ₗ[ℂ] (W →ₗ[ℂ] V)}
  (hq : ∀ z, g (β (q z)) = β z)

include ha
theorem lower_translated (x : ι → ℂ) (p : Pol ι) :
    A (R.op (β (q x)) p) = R.op (β x) (A p) := by
  apply MvPolynomial.funext
  intro z
  rw [ha]
  have he := R.lower_deriv (A p) z x
  simp only [ha,map_add,map_smul]
    at he
  simp_rw [mul_left_comm R.c c] at he
  exact ((R.lower_deriv p (q z) (q x)).const_mul c).unique he

include hq
theorem upper_translated (y : W →ₗ[ℂ] V) (hy : y ∈ P.creation Q) (hg : g y ∈ P.creation Q)
    (hB : ∀ x y, P.homB Q (g x) (g y) = P.homB Q x y) (p : Pol ι) :
    A (R.op y p) = R.op (g y) (A p) := by
  apply MvPolynomial.funext
  intro z
  rw [ha,R.upper _ hy,R.upper _ hg,ha,← hB (β (q z)) y,hq,mul_left_comm]

theorem action (hd : P.IsHoweDual Q) (ho : LinearMap.range β = P.polarization Q)
    (hx : ∀ x ∈ P.polarization Q, g x ∈ P.polarization Q)
    (hy : ∀ y ∈ P.creation Q, g y ∈ P.creation Q)
    (hB : ∀ x y, P.homB Q (g x) (g y) = P.homB Q x y) (f : W →ₗ[ℂ] V) :
    A * R.op f = R.op (g f) * A := by
  have hs : f ∈ P.polarization Q ⊔ P.creation Q := by
    rw [(P.isCompl_polarization_creation Q hd).sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨x,hx',y,hy',rfl⟩ := Submodule.mem_sup.mp hs
  obtain ⟨z,hz⟩ := LinearMap.mem_range.mp (show g x ∈ LinearMap.range β from ho.symm ▸ hx _ hx')
  have he : β (q z) = x := g.injective ((hq z).trans hz)
  apply LinearMap.ext
  intro p
  simp only [mul_apply_eq_comp,map_add,LinearMap.add_apply]
  have hl := R.lower_translated ha z p
  rw [he,hz] at hl
  rw [hl,R.upper_translated ha hq _ hy' (hy _ hy') hB]

end Oscillator
end BMSZ.Analysis.SectionTen.Moment.Fock
