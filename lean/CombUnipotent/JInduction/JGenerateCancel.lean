import CombUnipotent.JInduction.GeneratedModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath SignedPerm OAI.Saxl
open scoped Classical MonoidAlgebra

variable {H G U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- An injective ambient map detects every restricted intertwining equation. -/
theorem post_detects_intertwining (φ : H →* G) (A : Representation ℂ H U) (P : Representation ℂ G V) (f : A.IntertwiningMap (P.comp φ)) (B : Representation ℂ G Z) (j : B.IntertwiningMap P) (hj : Function.Injective j) (a : U →ₗ[ℂ] Z) (h : ∀ x, j (a x) = f x) : ∀ g : H, a ∘ₗ A g = (B.comp φ) g ∘ₗ a := by
  intro g
  apply LinearMap.ext
  intro x
  apply hj
  change j (a (A g x)) = j (B (φ g) (a x))
  calc
    j (a (A g x)) = f (A g x) := h (A g x)
    _ = (P.comp φ) g (f x) := IntertwiningMap.isIntertwining A (P.comp φ) f g x
    _ = (P.comp φ) g (j (a x)) := by rw [h x]
    _ = P (φ g) (j (a x)) := rfl
    _ = j (B (φ g) (a x)) := (IntertwiningMap.isIntertwining B P j (φ g) (a x)).symm

end BMSZ.Counting.JInduction
