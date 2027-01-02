import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Dual.Lemmas
import CombUnipotent.JInduction.Passage

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G X Y : Type} [Group G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]

/-- An intertwiner over the full subgroup has an ambient invariant kernel. -/
theorem right_dual_kernel (H : Subgroup G) (hH : H = ⊤) (U : Representation ℂ G X) (A : Representation ℂ H Y) (i : Representation.IntertwiningMap (U.comp H.subtype) A) :
    ∀ g : G, ∀ x ∈ LinearMap.ker i.toLinearMap, U g x ∈ LinearMap.ker i.toLinearMap := by
  intro g x hx
  have hg : g ∈ H := by
    rw [hH]
    exact Subgroup.mem_top g
  change i x = 0 at hx
  change i (U g x) = 0
  have h := IntertwiningMap.isIntertwining (U.comp H.subtype) A i (⟨g, hg⟩ : H) x
  rw [hx, map_zero] at h
  exact h

end BMSZ.Counting.JInduction
