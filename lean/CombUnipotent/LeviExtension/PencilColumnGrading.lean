import CombUnipotent.LeviExtension.PencilStringRealization

/-! # The involution law normalizes the swapped F-coordinate -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {U W X : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
    (g : U ≃ₗ[ℂ] V) (D : End ℂ V) (f : ((V × V) × W) ≃ₗ[ℂ] X)

/-- The involution law normalizes the swapped F-coordinate. -/
theorem pencil_column_grading
    (F : ((U × U) × W) ≃ₗ[ℂ] X)
    (he : ∀ a b w, F ((a,b),w) = f ((g a,D (g b)),w))
    (S : End ℂ X)
    (R : End ℂ W)
    (hd : ∀ a, D (D a) = a)
    (hs : ∀ a b w, S (f ((a,b),w)) = f ((D b,D a),R w)) :
    ∀ a b w, S (F ((a,b),w)) = F ((b,a),R w) := by
  intro a b w
  calc
    S (F ((a, b), w)) = S (f ((g a, D (g b)), w)) :=
      congrArg S (he a b w)
    _ = f ((D (D (g b)), D (g a)), R w) :=
      hs (g a) (D (g b)) w
    _ = f ((g b, D (g a)), R w) := by
      rw [hd (g b)]
    _ = F ((b, a), R w) :=
      (he b a (R w)).symm

end BMSZ.Theory.LeviExtension.Effective
