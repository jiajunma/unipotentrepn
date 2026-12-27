import CombUnipotent.Cartans.RealMatrixSpAdapted

/-! # Real diagonal transformations for all signs -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Standard
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData
variable {I : Type}

open Lines Sum
variable {t s r : ℕ} {A : Type}

open Module.End Regular Change
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {E : ClassicalSpace W}
  {H : Subgroup (V ≃ₗ[ℂ] V)} {N : Subgroup (W ≃ₗ[ℂ] W)}

namespace Data
variable [Fintype I] [DecidableEq I] (D : Data I)
  (f : Vec I ≃ₗ[ℂ] Vec I) {z : Vec I} (hz : ∀ x, f x = scales z x)

include hz in
theorem diagonal_iff : f ∈ D.space.realGroup ↔
    (∀ i, z i * z (D.pair i) = 1) ∧ (∀ i, z (D.bar i) = conj (z i)) := by
  constructor
  · intro hf
    constructor
    · intro i
      have he : ∀ x y, D.B (f x) (f y) = D.B x y := hf.1
      have ht := he (letter i) (letter (D.pair i))
      rw [hz,hz,letter_scale,letter_scale,LinearMap.BilinForm.smul_left,
        LinearMap.BilinForm.smul_right,D.B_letter,letter_apply,ite_eq_left rfl,mul_one,
        ← mul_assoc] at ht
      exact mul_right_cancel₀ (mul_ne_zero (left_ne_zero_of_mul_eq_one D.d_sq)
        (left_ne_zero_of_mul_eq_one (D.k_sq i))) (ht.trans (one_mul _).symm)
    · intro i
      have he : ∀ x, D.J (f x) = f (D.J x) := hf.2
      have ht := he (letter i)
      rw [hz,letter_scale,map_smulₛₗ,D.J_letter,map_smul,hz,letter_scale] at ht
      have hh := congrFun ht (D.bar i)
      simp only [Pi.smul_apply,smul_eq_mul,letter_apply,ite_true,mul_one] at hh
      exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (D.j_unit i))
        (hh.symm.trans (mul_comm _ _))
  · rintro ⟨hp,hr⟩
    constructor
    · intro x y
      change D.B (f x) (f y) = D.B x y
      rw [hz,hz,D.B_apply,D.B_apply]
      apply sum_congr rfl
      intro i _
      simp only [scales]
      rw [← mul_assoc _ (x i),mul_mul_mul_comm _ (z i),hp,mul_one]
    · intro x
      change D.J (f x) = f (D.J x)
      funext i
      obtain ⟨j,rfl⟩ := D.bar.surjective i
      rw [hz,hz,D.J_bar]
      simp [scales,D.J_bar,hr,mul_assoc]

end Data

end BMSZ.Counting.RealMatrix.Standard
