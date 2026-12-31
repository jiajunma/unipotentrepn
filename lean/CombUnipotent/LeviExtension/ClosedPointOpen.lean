import CombUnipotent.LeviExtension.ClosedPointKernel
import CombUnipotent.LeviExtension.FibreRationalPoint
import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-! # Apply the one-element closed-point lemma to d*a -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {A B Ω : Type} [CommRing A] [CommRing B] [Field Ω]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ Ω]
    (x : A →ₐ[ℂ] Ω) (a : A)

/-- Apply the one-element closed-point lemma to d*a. -/
theorem closed_point_open [Algebra.FiniteType ℂ A] (d : A) (hd : x d ≠ 0) (ha : x a ≠ 0) :
    ∃ z : A →ₐ[ℂ] ℂ, (∀ t : A, x t = 0 → z t = 0) ∧ z d ≠ 0 ∧ z a ≠ 0 := by
  have hda : x (d * a) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hd ha
  obtain ⟨z, hz, hp⟩ := closed_point_kernel (x := x) (a := d * a) hda
  refine ⟨z, hz, ?_, ?_⟩
  · intro hzd
    apply hp
    rw [map_mul, hzd, zero_mul]
  · intro hza
    apply hp
    rw [map_mul, hza, mul_zero]

end BMSZ.Theory.LeviExtension.Effective
