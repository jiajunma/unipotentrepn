import Mathlib.RepresentationTheory.Irreducible
import CombUnipotent.JInduction.JCentralOnCopy

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V W X : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]

/-- Nonzero intertwiners from a supported simple type detect a nonzero action. -/
theorem support_detect (I : Submodule ℂ (MonoidAlgebra ℂ G)) (U : Representation ℂ G V) (hU : U.IsIrreducible) (hu : ∃ a ∈ I, U.asAlgebraHom a ≠ 0) (P : Representation ℂ G W) (T : U.IntertwiningMap P) (ht : T ≠ 0) : ∃ a ∈ I, ∃ x, P.asAlgebraHom a (T x) ≠ 0 := by
  letI := hU
  have hT : Function.Injective T :=
    (Representation.IsIrreducible.injective_or_eq_zero T).resolve_right ht
  obtain ⟨a, ha, hna⟩ := hu
  refine ⟨a, ha, ?_⟩
  by_contra h
  push_neg at h
  apply hna
  apply LinearMap.ext
  intro x
  change U.asAlgebraHom a x = 0
  apply hT
  rw [map_zero, ← central_column_intertwiner U P T a x]
  exact h x

end BMSZ.Counting.JInduction
