import CombUnipotent.AC.LaurentLevels
import Mathlib.Analysis.Complex.Basic

/-! # The homogeneous Laurent image is contained in the Rees space
-/

noncomputable section
namespace BMSZ.AC.Rees
open BMSZ BMSZ.AC BMSZ.AC.Filtered Module
open scoped Classical

variable {X : Type} [AddCommGroup X] [Module ℂ X]

theorem laurent_into (F : Levels ℂ X) (J : Submodule ℂ (ℤ → X))
    (hp : ∀ (i : ℤ) (x : X), x ∈ F.piece i ↔ (fun n : ℤ ↦ if n = i then x else 0) ∈ J)
    (hs : ∀ z ∈ J, (Function.support z).Finite)
    (hg : ∀ z ∈ J, ∀ i : ℤ, (fun n : ℤ ↦ if n = i then z i else 0) ∈ J) :
  J ≤ F.rees := by
  intro z hz
  exact ⟨fun i => (hp i (z i)).mpr (hg z hz i), hs z hz⟩

end BMSZ.AC.Rees
