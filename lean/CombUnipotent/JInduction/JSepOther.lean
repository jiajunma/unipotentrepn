import Mathlib.RepresentationTheory.Irreducible
import CombUnipotent.JInduction.JSepIso

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V W X : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]

/-- Every other supported simple type has zero multiplicity when the action factors through the column. -/
theorem support_other (I : Submodule ℂ (MonoidAlgebra ℂ G)) (U : Representation ℂ G V) (hU : U.IsIrreducible) (hu : ∃ a ∈ I, U.asAlgebraHom a ≠ 0) (P : Representation ℂ G W) (S : Representation ℂ G X) (hS : S.IsIrreducible) (i : S.IntertwiningMap P) (q : P.IntertwiningMap S) (hf : ∀ a ∈ I, ∃ B : Module.End ℂ X, i.toLinearMap.comp (B.comp q.toLinearMap) = P.asAlgebraHom a) (hn : ¬ Nonempty (Representation.Equiv U S)) : finrank ℂ (U.IntertwiningMap P) = 0 := by
  have hzero : ∀ T : U.IntertwiningMap P, T = 0 := by
    intro T
    by_contra hT
    exact hn (support_equiv I U hU hu P S hS i q hf T hT)
  letI : Subsingleton (U.IntertwiningMap P) :=
    ⟨fun a b => (hzero a).trans (hzero b).symm⟩
  exact Module.finrank_eq_zero_of_subsingleton ℂ _

end BMSZ.Counting.JInduction
