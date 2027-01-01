import CombUnipotent.JInduction.JGenerateInclude
import CombUnipotent.JInduction.JGenerateInjective
import CombUnipotent.JInduction.GeneratedModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath SignedPerm OAI.Saxl
open scoped Classical MonoidAlgebra

variable {H G U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Every invariant subspace admits an equivariant projection fixing its elements. -/
theorem subrep_projection_exists [Finite G] (P : Representation ℂ G V) (S : Subrepresentation P) : ∃ L : P.IntertwiningMap P, (∀ x, L x ∈ S) ∧ (∀ x ∈ S, L x = x) := by
  obtain ⟨i, hi⟩ := generated_inclusion_exists P S
  have hi_inj : Function.Injective i :=
    generated_inclusion_injective P S i hi
  obtain ⟨R, hR⟩ := retract i hi_inj
  refine ⟨i.comp R, ?_, ?_⟩
  · intro x
    change i (R x) ∈ S
    rw [hi (R x)]
    exact (R x).property
  · intro x hx
    let y : S.toSubmodule := ⟨x, hx⟩
    have hy : i y = x := by
      rw [hi y]
    change i (R x) = x
    calc
      i (R x) = i (R (i y)) := by rw [hy]
      _ = i y := by rw [hR y]
      _ = x := hy

end BMSZ.Counting.JInduction
