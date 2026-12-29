import CombUnipotent.AC.Filtration
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Realizing the next coefficient in the obstruction image
-/

noncomputable section
namespace BMSZ.AC.Rees
open BMSZ Module BMSZ.Analysis.SectionTen.Moment
open scoped Classical

variable {V X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]

theorem obstruction_hit (F : Layers V X) (n : ℕ) {x : X} (hx : x ∈ F.space (n+1)) :
  (F.nextSpace n).mkQ x ∈ (F.obstruction n).range := by
  refine ⟨F.term (n + 1) ⟨x, hx⟩, ?_⟩
  rw [Layers.term, LinearMap.comp_apply, Layers.obstruction_mk]
  exact congrArg (F.nextSpace n).mkQ
    (show (if n + 1 = n + 1 then x else 0) = x from if_pos rfl)

end BMSZ.AC.Rees
