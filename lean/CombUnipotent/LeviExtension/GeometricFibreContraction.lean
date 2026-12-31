import CombUnipotent.LeviExtension.GeometricFibreZero
import CombUnipotent.LeviExtension.CharacterTensorExtend
import Mathlib.RingTheory.Ideal.Maps

/-! # Nonzero fibre values prevent membership in the contraction -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {A B Ω : Type} [CommRing A] [CommRing B] [Field Ω]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ Ω]
    (f : A →ₐ[ℂ] B) (x : A →ₐ[ℂ] Ω)

/-- Nonzero fibre values prevent membership in the contraction. -/
theorem geometric_fibre_contraction (f : A →ₐ[ℂ] B) (x : A →ₐ[ℂ] Ω)
    (hd : ∀ a : A, x a ≠ 0 → ∃ w : B →ₐ[ℂ] ℂ, (∀ t : A, x t = 0 → w (f t) = 0) ∧ w (f a) ≠ 0) :
    Ideal.comap f.toRingHom (Ideal.map f.toRingHom (RingHom.ker x.toRingHom)) ≤ RingHom.ker x.toRingHom := by
  intro a ha
  have haI : f a ∈ Ideal.map f.toRingHom (RingHom.ker x.toRingHom) := ha
  change x a = 0
  by_contra hx
  obtain ⟨w, hw, hwa⟩ := hd a hx
  let z : A →ₐ[ℂ] ℂ := w.comp f
  have hzw : ∀ a : A, w (f a) = z a := by
    intro a
    simp [z]
  have hz : RingHom.ker x.toRingHom ≤ RingHom.ker z.toRingHom := by
    intro t ht
    have hzt : z t = 0 := by
      rw [← hzw t]
      exact hw t (RingHom.mem_ker.mp ht)
    exact RingHom.mem_ker.mpr hzt
  have hI : Ideal.map f.toRingHom (RingHom.ker x.toRingHom) ≤ RingHom.ker w.toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro t ht
    change w (f t) = 0
    rw [hzw t]
    exact RingHom.mem_ker.mp (hz ht)
  have hwfa : w (f a) = 0 := RingHom.mem_ker.mp (hI haI)
  exact hwa hwfa

end BMSZ.Theory.LeviExtension.Effective
