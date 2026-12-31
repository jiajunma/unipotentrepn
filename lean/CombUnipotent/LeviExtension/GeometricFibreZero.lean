import CombUnipotent.LeviExtension.CharacterTensorExtend
import Mathlib.RingTheory.Ideal.Maps

/-! # The kernel condition pulls back through the mapped ideal -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {A B Ω : Type} [CommRing A] [CommRing B] [Field Ω]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ Ω]
    (f : A →ₐ[ℂ] B) (x : A →ₐ[ℂ] Ω)

/-- The kernel condition pulls back through the mapped ideal. -/
theorem geometric_fibre_zero (w : B →ₐ[ℂ] ℂ) (hw : ∀ t : A, x t = 0 → w (f t) = 0) : Ideal.map f.toRingHom (RingHom.ker x.toRingHom) ≤ RingHom.ker w.toRingHom := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  change w (f a) = 0
  exact hw a (by simpa using (RingHom.mem_ker.mp ha))

end BMSZ.Theory.LeviExtension.Effective
