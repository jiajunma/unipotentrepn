import CombUnipotent.LeviExtension.ActionExtensionApply

/-! # Pointwise composition gives the required linear map -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {A B Ω : Type} [CommRing A] [CommRing B] [Field Ω]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ Ω]

/-- Pointwise composition gives the required linear map. -/
theorem point_lift_retraction (i : A →ₐ[ℂ] B) (χ : A →ₐ[ℂ] Ω) (r : B →ₗ[ℂ] A) (hr : r 1 = 1)
    (hm : ∀ (a : A) (b : B), r (i a * b) = a * r b) :
    letI : Algebra A B := i.toRingHom.toAlgebra
    letI : Algebra A Ω := χ.toRingHom.toAlgebra
    ∃ f : B →ₗ[A] Ω, f 1 = 1 := by
  letI : Algebra A B := i.toRingHom.toAlgebra
  letI : Algebra A Ω := χ.toRingHom.toAlgebra
  let f : B →ₗ[A] Ω :=
    { toFun := fun b => χ (r b),
      map_add' := by intro b b'; simp only [map_add],
      map_smul' := by
        intro a b
        change χ (r (i a * b)) = χ a * χ (r b)
        rw [hm a b, map_mul] }
  refine ⟨f, ?_⟩
  change χ (r 1) = 1
  rw [hr, map_one]

end BMSZ.Theory.LeviExtension.Effective
