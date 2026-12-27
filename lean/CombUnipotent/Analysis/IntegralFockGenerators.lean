import CombUnipotent.Analysis.IntegralFockCovariance

/-! # Construction of the Heisenberg action for every polarization chart -/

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

def derivatives (c : ℂ) : (ι → ℂ) →ₗ[ℂ] Module.End ℂ (Pol ι) :=
  ∑ i, LinearMap.smulRight (c • LinearMap.proj (R := ℂ) i) (pderiv i).toLinearMap

def multiplier (P : ClassicalSpace W) (Q : ClassicalSpace V)
    (β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)) (c : ℂ) :
    (W →ₗ[ℂ] V) →ₗ[ℂ] (Pol ι) :=
  ∑ i, LinearMap.smulRight ((2*c*P.d) • P.homB Q (β (Pi.basisFun ℂ ι i))) (X i)

theorem derivatives_apply (c : ℂ) (x : ι → ℂ) (p : Pol ι) :
    derivatives c x p = ∑ i, (c * x i) • pderiv i p := by
  simp [derivatives,LinearMap.sum_apply]

theorem multiplier_apply (c : ℂ) (y : W →ₗ[ℂ] V) :
    multiplier P Q β c y =
    ∑ i, ((2*c*P.d) * P.homB Q (β (Pi.basisFun ℂ ι i)) y) • (X i : Pol ι) := by
  simp [multiplier,LinearMap.sum_apply]

theorem multiplier_eval (c : ℂ) (y : W →ₗ[ℂ] V) (z : ι → ℂ) :
    eval z (multiplier P Q β c y) = (2*c*P.d) * P.homB Q (β z) y := by
  rw [multiplier_apply,map_sum]
  conv_rhs => rw [← (Pi.basisFun ℂ ι).sum_repr z]
  simp only [Pi.basisFun_repr,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    ← C_mul',map_mul,eval_C,eval_X,Finset.mul_sum,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem exists_oscillator (C : Chart P Q α β) : Nonempty (Oscillator P Q β) := by
  obtain ⟨c,hc⟩ := scale_exists P
  obtain ⟨l,hl⟩ := β.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr C.injective)
  let μ := (LinearMap.mul ℂ (Pol ι)).comp (multiplier P Q β c)
  let h := P.isCompl_polarization_creation Q C.dual
  refine ⟨c,hc,LinearMap.ofIsCompl h
    ((derivatives c).comp (l.comp (P.polarization Q).subtype)) (μ.comp (P.creation Q).subtype),?_,?_⟩
  · intro x p
    rw [LinearMap.ofIsCompl_apply_left h (⟨β x,C.polarized x⟩ : P.polarization Q)]
    change derivatives c (l (β x)) p = _
    rw [show l (β x) = x from DFunLike.congr_fun hl x,derivatives_apply]
  intro y hy z p
  rw [LinearMap.ofIsCompl_apply_right h (⟨y,hy⟩ : P.creation Q)]
  change eval z (multiplier P Q β c y * p) = _
  rw [map_mul,multiplier_eval]

variable (R : Oscillator P Q β)

theorem upper_eq (y : W →ₗ[ℂ] V) (hy : y ∈ P.creation Q) (p : Pol ι) :
    R.op y p = multiplier P Q β R.c y * p := by
  apply MvPolynomial.funext
  intro z
  rw [R.upper _ hy,map_mul,multiplier_eval]

theorem multiplier_deriv (c : ℂ) (y : W →ₗ[ℂ] V) (i : ι) :
    pderiv i (multiplier P Q β c y) =
      C ((2*c*P.d) * P.homB Q (β (Pi.basisFun ℂ ι i)) y) := by
  rw [multiplier_apply,map_sum,sum_eq_single i]
  · rw [(pderiv i).map_smul,pderiv_X_self,← C_mul',mul_one]
  · intro j _ hj
    rw [(pderiv i).map_smul,pderiv_X_of_ne hj,smul_zero]
  simp

end Oscillator
end BMSZ.Analysis.SectionTen.Moment.Fock
