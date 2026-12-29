import CombUnipotent.Homogeneous.OpenFrame

/-! # Invariant fractions above a principal open -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {A B K L : Type*} [CommRing A] [CommRing B] [Field K] [Field L]
variable {C R : Type*} [CommRing C] [CommRing R] [Algebra K A] [Algebra K B]
  [Algebra K C] [Algebra K R] [Algebra K L]
variable (π : A →ₐ[K] B) (a : A) (d : B)
  [IsAlgClosed K] [Algebra.FiniteType K B]

/-- All lifts in the specified open have nonzero denominator. -/
def GoodDenominator : Prop :=
  ∀ x : B →ₐ[K] K, x (π a) ≠ 0 → x d ≠ 0

/-- Equality of the two fractions on pairs of closed points in one fibre. -/
def ConstantRatio (f : B) : Prop :=
  ∀ x y : B →ₐ[K] K, x (π a) ≠ 0 → (∀ c, x (π c) = y (π c)) →
    x f * y d = x d * y f

theorem denominator_transfer (hd : GoodDenominator π a d)
    (x : B →ₐ[K] L) (hx : x (π a) ≠ 0) : x d ≠ 0 := by
  obtain ⟨u,hu,h⟩ := specialize x hx
  exact fun hz ↦ hd u hu (h d hz)

theorem ratio_transfer {f : B} (hf : ConstantRatio π a d f)
    (x y : B →ₐ[K] L) (hx : x (π a) ≠ 0) (he : ∀ c, x (π c) = y (π c)) :
    x f * y d = x d * y f := by
  have h := pair_transfer π x y he
    ((π a ⊗ₜ[K] (1 : B)) * (f ⊗ₜ[K] d))
    ((π a ⊗ₜ[K] (1 : B)) * (d ⊗ₜ[K] f)) (by
      intro u v huv
      simp only [map_mul,pair_tmul,map_one,mul_one]
      by_cases hu : u (π a) = 0
      · rw [hu,zero_mul,zero_mul]
      rw [hf u v hu huv])
  simp only [map_mul,pair_tmul,map_one,mul_one] at h
  exact mul_left_cancel₀ hx h

end BMSZ.Homogeneous
