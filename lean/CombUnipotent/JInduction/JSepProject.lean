import Mathlib.RepresentationTheory.Irreducible
import CombUnipotent.JInduction.JSepDetect

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V W X : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]

/-- The projection of a nonzero intertwiner to the fixed column is nonzero. -/
theorem support_projection (I : Submodule ℂ (MonoidAlgebra ℂ G)) (U : Representation ℂ G V) (hU : U.IsIrreducible) (hu : ∃ a ∈ I, U.asAlgebraHom a ≠ 0) (P : Representation ℂ G W) (S : Representation ℂ G X) (i : S.IntertwiningMap P) (q : P.IntertwiningMap S) (hf : ∀ a ∈ I, ∃ B : Module.End ℂ X, i.toLinearMap.comp (B.comp q.toLinearMap) = P.asAlgebraHom a) (T : U.IntertwiningMap P) (ht : T ≠ 0) : q.comp T ≠ 0 := by
  obtain ⟨a, ha, x, hx⟩ := support_detect I U hU hu P T ht
  obtain ⟨B, hB⟩ := hf a ha
  intro h
  apply hx
  rw [← hB]
  have hqx : q (T x) = 0 := by
    have h' := congrArg (fun f : U.IntertwiningMap S => f x) h
    exact h'
  change i (B (q (T x))) = 0
  simp only [hqx, map_zero]

end BMSZ.Counting.JInduction
