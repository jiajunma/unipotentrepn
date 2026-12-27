import CombUnipotent.Analysis.IntegralFockDerivative

/-! # The polynomial Heisenberg generators and the symmetric correction -/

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

variable [FiniteDimensional ℂ W] [FiniteDimensional ℂ V] [Fintype ι]

omit [FiniteDimensional ℂ W] in
theorem scale_exists (P : ClassicalSpace W) : ∃ c : ℂ, c*c = I * P.d := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (I * P.d) (show 0 < 2 by decide)
  exact ⟨c,by rw [← pow_two,hc]⟩

structure Oscillator (P : ClassicalSpace W) (Q : ClassicalSpace V)
    (β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)) where
  c : ℂ
  scale : c*c = I * P.d
  op : (W →ₗ[ℂ] V) →ₗ[ℂ] Module.End ℂ (Pol ι)
  lower : ∀ x p, op (β x) p = ∑ i, (c * x i) • pderiv i p
  upper : ∀ y ∈ P.creation Q, ∀ z p, eval z (op y p) =
    (2*c*P.d) * P.homB Q (β z) y * eval z p

namespace Oscillator
variable (R : Oscillator P Q β)

omit [FiniteDimensional ℂ V] in
theorem scale_commutator : R.c * (2 * R.c * P.d) = 2 * I := by
  calc
    _ = 2 * (R.c * R.c) * P.d := by ring
    _ = _ := by rw [R.scale,mul_assoc 2,mul_assoc I,P.d_sq,mul_one]

omit [FiniteDimensional ℂ V] in
theorem scale_ne : R.c ≠ 0 := by
  intro h
  have hh := R.scale_commutator
  rw [h,zero_mul] at hh
  exact mul_ne_zero two_ne_zero Complex.I_ne_zero hh.symm

omit [FiniteDimensional ℂ V] in
theorem lower_basis (i : ι) (p : Pol ι) :
    R.op (β (Pi.basisFun ℂ ι i)) p = R.c • pderiv i p := by
  rw [R.lower,sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.basisFun_apply,hj]
  simp

theorem coordinate (hp : ∀ z, β z ∈ P.polarization Q) (hd : P.IsHoweDual Q) (hi : LinearMap.ker β = ⊥) (i : ι) :
    ∃ y ∈ P.creation Q, ∀ p, R.op y p = p * X i := by
  let A := P.howeSpace Q hd
  obtain ⟨l,hl⟩ := β.exists_leftInverse_of_injective hi
  let r := 2 * R.c * P.d
  have hr : r ≠ 0 := by
    intro hr
    have hh : R.c * r = 2 * I := R.scale_commutator
    exact mul_ne_zero two_ne_zero Complex.I_ne_zero (hh.symm.trans (by rw [hr,mul_zero]))
  let L := r⁻¹ • (LinearMap.proj (R := ℂ) i).comp l
  let w := ((A.B.flip.toDual A.nondegenerate.flip).symm L)
  have he (z) : P.homB Q (β z) w = r⁻¹ * z i := by
    have h := LinearMap.BilinForm.apply_toDual_symm_apply (B := A.B.flip)
      (hB := A.nondegenerate.flip) L (β z)
    change P.homB Q (β z) w = r⁻¹ * l (β z) i at h
    rw [h,show l (β z) = z from DFunLike.congr_fun hl z]
  have hw : w ∈ P.polarization Q ⊔ P.creation Q := by
    rw [(P.isCompl_polarization_creation Q hd).sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp hw
  refine ⟨y,hy,fun p ↦ ?_⟩
  apply MvPolynomial.funext
  intro z
  rw [R.upper _ hy,map_mul,eval_X,mul_comm (eval z p)]
  have h := he z
  rw [← hxy,map_add] at h
  rw [(P.orthogonal_polarization Q hd x).mpr hx _ (hp z),zero_add] at h
  rw [h,mul_inv_cancel_left₀ hr]

end Oscillator
end BMSZ.Analysis.SectionTen.Moment.Fock
