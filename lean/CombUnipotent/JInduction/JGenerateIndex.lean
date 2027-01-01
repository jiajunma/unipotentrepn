import CombUnipotent.JInduction.JGenerateInjective
import CombUnipotent.JInduction.JGenerateImage
import CombUnipotent.JInduction.GeneratedModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath SignedPerm OAI.Saxl
open scoped Classical MonoidAlgebra

variable {H G U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Containment in any subrepresentation is tested by its inclusion on Hom spaces. -/
theorem generated_post_index (φ : H →* G) (A : Representation ℂ H U) (P : Representation ℂ G V) (f : A.IntertwiningMap (P.comp φ)) (S : Subrepresentation P) (i : S.toRepresentation.IntertwiningMap P) (hi : ∀ x, i x = x.val) : generated φ A P f ≤ S ↔ f ∈ LinearMap.range (post φ A i) := by
  have hinj : Function.Injective i := generated_inclusion_injective P S i hi
  have hle : i.range ≤ S := by
    intro v hv
    obtain ⟨x, hx⟩ :=
      (IntertwiningMap.mem_range S.toRepresentation P i v).mp hv
    rw [← hx, hi x]
    exact x.property
  have hS : S ≤ i.range := by
    intro v hv
    apply (IntertwiningMap.mem_range S.toRepresentation P i v).mpr
    exact ⟨⟨v, hv⟩, hi ⟨v, hv⟩⟩
  have hp := generated_post_image φ A P f S.toRepresentation i hinj
  constructor
  · intro h
    apply hp.mp
    intro v hv
    exact hS (h hv)
  · intro h
    have h' : generated φ A P f ≤ i.range := hp.mpr h
    intro v hv
    exact hle (h' hv)

end BMSZ.Counting.JInduction
