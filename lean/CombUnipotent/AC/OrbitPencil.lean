import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Failure of surjectivity at a common direction
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {k X Y : Type} [Field k] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

theorem singular_pencil [FiniteDimensional k X] [FiniteDimensional k Y]
    (f g : X ≃ₗ[k] Y) (c : k) (x : X) (hx : x ≠ 0) (e : f x = c • g x) :
  ¬ Function.Surjective (f.toLinearMap - c • g.toLinearMap) := by
  intro hsurj
  have hinj : Function.Injective (f.toLinearMap - c • g.toLinearMap) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank f.finrank_eq).mpr hsurj
  apply hx
  apply hinj
  change f x - c • g x = f 0 - c • g 0
  simp [e]

end BMSZ.AC.Orbit
