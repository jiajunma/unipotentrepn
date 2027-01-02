import CombUnipotent.JInduction.Passage
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.RepresentationTheory.Intertwining
import CombUnipotent.JInduction.JDualStable
import CombUnipotent.JInduction.JRightFirstRange

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G X Y Z : Type} [Group G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]

/-- The nonzero row onto a simple type is surjective at full subgroup. -/
theorem right_row_onto (H : Subgroup G) (hH : H = ⊤) (S : Representation ℂ G X) (hs : S.IsIrreducible) (B : Representation ℂ H Y) (q : B.IntertwiningMap (S.comp H.subtype)) (hn : q ≠ 0) : Function.Surjective q := by
  rcases right_dual_stable S hs (LinearMap.range q.toLinearMap)
      (right_row_range H hH S B q) with h | h
  · exfalso
    apply hn
    have hlin : q.toLinearMap = 0 := LinearMap.range_eq_bot.mp h
    apply Representation.IntertwiningMap.ext
    exact hlin
  · have hsurj : Function.Surjective q.toLinearMap := LinearMap.range_eq_top.mp h
    intro y
    obtain ⟨x, hx⟩ := hsurj y
    refine ⟨x, ?_⟩
    change q.toLinearMap x = y
    exact hx

end BMSZ.Counting.JInduction
