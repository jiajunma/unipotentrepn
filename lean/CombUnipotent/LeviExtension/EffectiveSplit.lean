import CombUnipotent.LeviExtension.WittPower
import CombUnipotent.LeviExtension.EffectiveLift

/-! # Polynomial splitting with any invertible coefficient -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

open CompactBase

variable {S X : Type} [CommRing S] [Algebra ℂ S] [Ring X] [Algebra ℂ X]

theorem cubic_pure (S : Type) [CommRing S] [Algebra ℂ S] {a : X} (ha : a ^ 3 = a) :
    ((1 : S) ⊗ₜ[ℂ] a) ^ 3 = (1 : S) ⊗ₜ[ℂ] a := by
  simp only [pow_succ,pow_zero,one_mul,Algebra.TensorProduct.tmul_mul_tmul] at ha ⊢
  rw [ha]

omit [Algebra ℂ S] in
theorem split_scalar {B : Type} [Ring B] [Algebra S B] {a y : B}
    (ha : a ^ 3 = a) (hl : a*y = 0) (hr : y*a = 0)
    {m : ℕ} (hm : Even m) (hy : y ^ (m+1) = 0) {c d : S} (hc : d*c = 1) :
    d^(m+1) • (c • a + y)^(m+1) = a := by
  have h₁ : (c • a) * y = 0 := by rw [smul_mul_assoc,hl,smul_zero]
  have h₂ : y * (c • a) = 0 := by rw [mul_smul_comm,hr,smul_zero]
  rw [orthogonal_pow h₁ h₂,hy,add_zero,smul_pow,cubic_odd ha hm,
    smul_smul,← mul_pow,hc,one_pow,one_smul]

end BMSZ.Theory.LeviExtension.Effective
