import CombUnipotent.LeviExtension.CharacterTensorExtend
import Mathlib.RingTheory.Ideal.Maps

/-! # Comap membership reduces to kernel membership -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {A B Ω : Type} [CommRing A] [CommRing B] [Field Ω]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ Ω]
    (f : A →ₐ[ℂ] B) (x : A →ₐ[ℂ] Ω)

/-- Comap membership reduces to kernel membership. -/
theorem geometric_fibre_image (Q : Ideal B) (hQ : Q.comap f.toRingHom = RingHom.ker x.toRingHom) : ∀ a : A, f a ∈ Q ↔ x a = 0 := by
  intro a
  change a ∈ Q.comap f.toRingHom ↔ x a = 0
  rw [hQ]
  exact RingHom.mem_ker

end BMSZ.Theory.LeviExtension.Effective
