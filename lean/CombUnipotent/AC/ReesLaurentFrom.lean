import CombUnipotent.AC.LaurentAtoms
import Mathlib.Analysis.Complex.Basic

/-! # Every Laurent section is spanned by its homogeneous components
-/

noncomputable section
namespace BMSZ.AC.Rees
open BMSZ BMSZ.AC BMSZ.AC.Filtered Module
open scoped Classical

variable {X : Type} [AddCommGroup X] [Module ℂ X]

theorem laurent_from (F : Levels ℂ X) (J : Submodule ℂ (ℤ → X))
    (hp : ∀ (i : ℤ) (x : X), x ∈ F.piece i ↔ (fun n : ℤ ↦ if n = i then x else 0) ∈ J) :
  F.rees ≤ J := by
  intro z hz
  change (⟨z, hz⟩ : F.rees).val ∈ J
  refine BMSZ.AC.Relative.induction (P := fun v : F.rees => v.val ∈ J) ⟨z, hz⟩ ?_ ?_ ?_
  · exact J.zero_mem
  · intro x y hx hy
    exact J.add_mem hx hy
  · intro i x
    exact (hp i x.val).mp x.prop

end BMSZ.AC.Rees
