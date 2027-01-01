import CombUnipotent.JInduction.JTensorModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath
open scoped Classical TensorProduct MonoidAlgebra

variable {G H U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Maschke gives an actual equivariant retraction on the restriction. -/
theorem restriction_retraction_exists [Finite H] (φ : H →* G) (A : Representation ℂ H U) (P : Representation ℂ G V) (f : A.IntertwiningMap (P.comp φ)) (hf : f ≠ 0) (hA : A.IsIrreducible) : ∃ q : Representation.IntertwiningMap (P.comp φ) A, q.toLinearMap.comp f.toLinearMap = LinearMap.id := by
  letI : A.IsIrreducible := hA
  have hinj := (IsIrreducible.injective_or_eq_zero f).resolve_right hf
  obtain ⟨q, hq⟩ := retract f hinj
  refine ⟨q, ?_⟩
  apply LinearMap.ext
  intro x
  exact hq x

end BMSZ.Counting.JInduction
