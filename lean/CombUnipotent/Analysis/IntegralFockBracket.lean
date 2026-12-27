import CombUnipotent.Analysis.IntegralFockGenerators

/-! # Verification of the polynomial Heisenberg bracket with central character exp(i t) -/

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

variable [FiniteDimensional ℂ W] [Fintype ι]

namespace Oscillator
variable (R : Oscillator P Q β)

theorem lower_lower (x y : ι → ℂ) (p : Pol ι) :
    R.op (β x) (R.op (β y) p) = R.op (β y) (R.op (β x) p) := by
  simp only [R.lower,map_sum,Derivation.map_smul,Finset.smul_sum,smul_smul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [pderiv_comm,mul_comm (R.c * x j)]

theorem upper_upper (x y : W →ₗ[ℂ] V) (hx : x ∈ P.creation Q) (hy : y ∈ P.creation Q)
    (p : Pol ι) : R.op x (R.op y p) = R.op y (R.op x p) := by
  rw [R.upper_eq _ hx,R.upper_eq _ hy,R.upper_eq _ hy,R.upper_eq _ hx,mul_left_comm]

theorem lower_upper (x : ι → ℂ) (y : W →ₗ[ℂ] V) (hy : y ∈ P.creation Q) (p : Pol ι) :
    R.op (β x) (R.op y p) - R.op y (R.op (β x) p) = (2*I*P.homB Q (β x) y) • p := by
  rw [R.upper_eq _ hy,R.upper_eq _ hy,R.lower,R.lower,Finset.mul_sum,← sum_sub_distrib]
  conv_rhs => rw [← (Pi.basisFun ℂ ι).sum_repr x]
  simp only [Pi.basisFun_repr,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    Finset.mul_sum,smul_eq_mul,Finset.sum_smul]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [pderiv_mul,multiplier_deriv,C_mul',smul_add,mul_smul_comm,add_sub_cancel_right,smul_smul]
  congr 1
  rw [← R.scale_commutator]
  ring

theorem bracket (hd : P.IsHoweDual Q) (ho : LinearMap.range β = P.polarization Q)
    (x y : W →ₗ[ℂ] V) (p : Pol ι) :
    R.op x (R.op y p) - R.op y (R.op x p) = (2*I*P.homB Q x y) • p := by
  have split (w : W →ₗ[ℂ] V) : ∃ a b, b ∈ P.creation Q ∧ β a + b = w := by
    have hw : w ∈ LinearMap.range β ⊔ P.creation Q := by
      rw [ho,(P.isCompl_polarization_creation Q hd).sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨_,⟨a,rfl⟩,b,hb,he⟩ := Submodule.mem_sup.mp hw
    exact ⟨a,b,hb,he⟩
  obtain ⟨u,v,hv,rfl⟩ := split x
  obtain ⟨a,b,hb,rfl⟩ := split y
  have hm (z) : β z ∈ P.polarization Q := ho ▸ LinearMap.mem_range_self β z
  simp only [map_add,LinearMap.add_apply,(P.orthogonal_polarization Q hd _).mpr (hm a) _ (hm u),
    (P.orthogonal_creation Q hd _).mpr hb _ hv,add_zero,zero_add,mul_add,add_smul]
  rw [P.homB_swap Q hd (β a) v,mul_neg,neg_smul,
    ← R.lower_upper _ _ hv,← R.lower_upper _ _ hb,R.lower_lower,R.upper_upper _ _ hv hb]
  abel

end Oscillator
end BMSZ.Analysis.SectionTen.Moment.Fock
