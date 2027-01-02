import Mathlib.RepresentationTheory.Irreducible
import CombUnipotent.JInduction.JSepDetect

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V W X : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]

/-- A supported simple type has zero multiplicity in an annihilated target. -/
theorem support_killed (I : Submodule ℂ (MonoidAlgebra ℂ G)) (U : Representation ℂ G V) (hU : U.IsIrreducible) (hu : ∃ a ∈ I, U.asAlgebraHom a ≠ 0) (P : Representation ℂ G W) (hz : ∀ a ∈ I, P.asAlgebraHom a = 0) : finrank ℂ (U.IntertwiningMap P) = 0 := by
  classical
  have hT : ∀ T : U.IntertwiningMap P, T = 0 := by
    intro T
    by_contra ht
    obtain ⟨a, ha, x, hx⟩ := support_detect I U hU hu P T ht
    apply hx
    rw [hz a ha]
    simp
  letI : Subsingleton (U.IntertwiningMap P) :=
    ⟨fun T S => (hT T).trans (hT S).symm⟩
  exact Module.finrank_eq_zero_of_subsingleton ℂ _

end BMSZ.Counting.JInduction
