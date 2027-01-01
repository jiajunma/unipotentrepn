import CombUnipotent.JInduction.JGenerateInclude
import CombUnipotent.JInduction.JGenerateIndex
import CombUnipotent.JInduction.JGenerateKernel
import CombUnipotent.JInduction.GeneratedModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath SignedPerm OAI.Saxl
open scoped Classical MonoidAlgebra

variable {H G U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Vanishing for the subgroup type forces vanishing for the generated type. -/
theorem generated_no_map [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ Z]
    (φ : H →* G) (A : Representation ℂ H U) (P : Representation ℂ G V)
    (f : A.IntertwiningMap (P.comp φ)) (Z0 : Representation ℂ G Z)
    (h : finrank ℂ (A.IntertwiningMap (Z0.comp φ)) = 0)
    (L : (generated φ A P f).toRepresentation.IntertwiningMap Z0) :
    L = 0 := by
  obtain ⟨i, hi⟩ := generated_inclusion_exists P (generated φ A P f)
  have hmem :=
    (generated_post_index φ A P f (generated φ A P f) i hi).mp le_rfl
  obtain ⟨a, ha⟩ := hmem
  have ha' : ∀ x, (a x).val = f x := by
    intro x
    rw [← hi (a x)]
    exact congrArg (fun F : A.IntertwiningMap (P.comp φ) => F x) ha
  have hpost : post φ A L a = 0 := by
    by_contra hne
    haveI : Nontrivial (A.IntertwiningMap (Z0.comp φ)) :=
      ⟨⟨post φ A L a, 0, hne⟩⟩
    have hpos : 0 < finrank ℂ (A.IntertwiningMap (Z0.comp φ)) := by
      apply Module.finrank_pos
    rw [h] at hpos
    exact (Nat.lt_irrefl 0) hpos
  have hL : ∀ x, L (a x) = 0 := by
    intro x
    exact congrArg (fun F : A.IntertwiningMap (Z0.comp φ) => F x) hpost
  exact generated_map_zero φ A P f a ha' Z0 L hL

end BMSZ.Counting.JInduction
