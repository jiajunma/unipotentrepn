import CombUnipotent.LeviExtension.CharacterTensorExtend
import Mathlib.RingTheory.Ideal.Maps

/-! # Every element of the mapped kernel vanishes under w -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {A B Ω : Type} [CommRing A] [CommRing B] [Field Ω]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ Ω]
    (f : A →ₐ[ℂ] B) (x : A →ₐ[ℂ] Ω)

/-- Every element of the mapped kernel vanishes under w. -/
theorem geometric_fibre_kernel
    (z : A →ₐ[ℂ] ℂ) (w : B →ₐ[ℂ] ℂ)
    (hz : RingHom.ker x.toRingHom ≤ RingHom.ker z.toRingHom)
    (hzw : ∀ a : A, w (f a) = z a) :
    Ideal.map f.toRingHom (RingHom.ker x.toRingHom) ≤ RingHom.ker w.toRingHom := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  have hza : z a = 0 := RingHom.mem_ker.mp (hz ha)
  change w (f a) = 0
  exact (hzw a).trans hza

end BMSZ.Theory.LeviExtension.Effective
