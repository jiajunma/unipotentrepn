import CombUnipotent.LeviExtension.PencilStringLift
import CombUnipotent.LeviExtension.PencilChainMatrix
import CombUnipotent.LeviExtension.PencilChainDeformation

/-! # The average of the two lift images belongs to H -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (i : Fin n) (z : ℂ) (H : Submodule ℂ (Fin (n+1) → V))

/-- The average of the two lift images belongs to H. -/
theorem pencil_string_image (i : Fin n) (H : Submodule ℂ (Fin (n+1) → V)) (j : Fin (n+1)) (ha : ∀ l : Fin (n+1), j < l → ∀ v : V, slot l v ∈ H) : ∀ v : V, pencilChainMatrix i (slot j v) ∈ H := by
  intro v
  have h1 : pencilChainLift i (slot j v) ∈ H :=
    pencil_string_lift (i := i) (H := H) j ha v
  have h2 : pencilChainLift i.rev (slot j v) ∈ H :=
    pencil_string_lift (i := i.rev) (H := H) j ha v
  simpa [pencilChainMatrix] using H.smul_mem (1 / 2 : ℂ) (H.add_mem h1 h2)

end BMSZ.Theory.LeviExtension.Effective
