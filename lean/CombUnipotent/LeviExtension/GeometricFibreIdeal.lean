import CombUnipotent.LeviExtension.CharacterTensorExtend
import Mathlib.RingTheory.Ideal.Maps

/-! # The kernel is contained in the comap of its mapped ideal -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {A B Ω : Type} [CommRing A] [CommRing B] [Field Ω]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ Ω]
    (f : A →ₐ[ℂ] B) (x : A →ₐ[ℂ] Ω)

/-- The kernel is contained in the comap of its mapped ideal. -/
theorem geometric_fibre_ideal (f : A →ₐ[ℂ] B) (x : A →ₐ[ℂ] Ω) : RingHom.ker x.toRingHom ≤ Ideal.comap f.toRingHom (Ideal.map f.toRingHom (RingHom.ker x.toRingHom)) := by
  exact Ideal.le_comap_map

end BMSZ.Theory.LeviExtension.Effective
