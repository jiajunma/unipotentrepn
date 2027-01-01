import CombUnipotent.JInduction.JGenerateInclude
import CombUnipotent.JInduction.JGenerateLeast
import CombUnipotent.JInduction.GeneratedModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath SignedPerm OAI.Saxl
open scoped Classical MonoidAlgebra

variable {H G U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Any subrepresentation of the generated space containing the lift is the whole space. -/
theorem generated_lift_spans (φ : H →* G) (A : Representation ℂ H U) (P : Representation ℂ G V) (f : A.IntertwiningMap (P.comp φ)) (a : A.IntertwiningMap ((generated φ A P f).toRepresentation.comp φ)) (ha : ∀ x, (a x).val = f x) (T : Subrepresentation (generated φ A P f).toRepresentation) (ht : ∀ x, a x ∈ T) : T = ⊤ := by
  obtain ⟨i, hi⟩ := generated_inclusion_exists P (generated φ A P f)
  obtain ⟨j, hj⟩ := generated_inclusion_exists (generated φ A P f).toRepresentation T
  have hgen : generated φ A P f ≤ (i.comp j).range := by
    apply generated_le φ A P f
    intro x
    rw [IntertwiningMap.mem_range]
    refine ⟨⟨a x, ht x⟩, ?_⟩
    change i (j ⟨a x, ht x⟩) = f x
    rw [hj, hi]
    exact ha x
  refine le_antisymm le_top ?_
  intro y hy
  have hyR : y.val ∈ (i.comp j).range := hgen y.property
  rw [IntertwiningMap.mem_range] at hyR
  obtain ⟨z, hz⟩ := hyR
  change i (j z) = y.val at hz
  have hzy : z.val = y := by
    apply Subtype.ext
    rw [hj, hi] at hz
    exact hz
  rw [← hzy]
  exact z.property

end BMSZ.Counting.JInduction
