import Mathlib.RepresentationTheory.Irreducible
import CombUnipotent.JInduction.JSepProject

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V W X : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]

/-- The supported simple type of a nonzero intertwiner is equivalent to the fixed simple column. -/
theorem support_equiv (I : Submodule ℂ (MonoidAlgebra ℂ G)) (U : Representation ℂ G V) (hU : U.IsIrreducible) (hu : ∃ a ∈ I, U.asAlgebraHom a ≠ 0) (P : Representation ℂ G W) (S : Representation ℂ G X) (hS : S.IsIrreducible) (i : S.IntertwiningMap P) (q : P.IntertwiningMap S) (hf : ∀ a ∈ I, ∃ B : Module.End ℂ X, i.toLinearMap.comp (B.comp q.toLinearMap) = P.asAlgebraHom a) (T : U.IntertwiningMap P) (ht : T ≠ 0) : Nonempty (Representation.Equiv U S) := by
  letI := hU
  letI := hS
  have hcomp : q.comp T ≠ 0 :=
    support_projection I U hU hu P S i q hf T ht
  have hbi : Function.Bijective (q.comp T) :=
    (Representation.IsIrreducible.bijective_or_eq_zero (q.comp T)).resolve_right hcomp
  exact ⟨(q.comp T).ofBijective hbi⟩

end BMSZ.Counting.JInduction
