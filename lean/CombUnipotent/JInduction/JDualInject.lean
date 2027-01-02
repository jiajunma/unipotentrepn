import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Dual.Lemmas
import CombUnipotent.JInduction.Passage
import CombUnipotent.JInduction.JDualStable
import CombUnipotent.JInduction.JDualKernel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G X Y : Type} [Group G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]

/-- A nonzero intertwiner from the simple type over the full subgroup is injective. -/
theorem right_dual_inject (H : Subgroup G) (hH : H = ⊤) (U : Representation ℂ G X) (hU : U.IsIrreducible) (A : Representation ℂ H Y) (i : Representation.IntertwiningMap (U.comp H.subtype) A) (hi : i ≠ 0) : Function.Injective i := by
  rcases right_dual_stable U hU (LinearMap.ker i.toLinearMap) (right_dual_kernel H hH U A i) with hbot | htop
  · intro x y hxy
    exact LinearMap.ker_eq_bot.mp hbot hxy
  · exfalso
    apply hi
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    have hx : x ∈ LinearMap.ker i.toLinearMap := by
      rw [htop]
      simp
    have hix : i x = 0 := hx
    exact hix

end BMSZ.Counting.JInduction
