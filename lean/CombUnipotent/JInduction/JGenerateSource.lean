import CombUnipotent.JInduction.JGenerateInclude
import CombUnipotent.JInduction.JGenerateInjective
import CombUnipotent.JInduction.JGenerateIndex
import CombUnipotent.JInduction.JGenerateLiftNe
import CombUnipotent.JInduction.GeneratedModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath SignedPerm OAI.Saxl
open scoped Classical MonoidAlgebra

variable {H G U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The input occurs once in the restriction of the span. -/
theorem generated_source_once [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] (φ : H →* G) (A : Representation ℂ H U) (P : Representation ℂ G V) (f : A.IntertwiningMap (P.comp φ)) (hf : f ≠ 0) (hm : finrank ℂ (A.IntertwiningMap (P.comp φ)) = 1) : finrank ℂ (A.IntertwiningMap ((generated φ A P f).toRepresentation.comp φ)) = 1 := by
  obtain ⟨i, hi⟩ := generated_inclusion_exists P (generated φ A P f)
  have hmem : f ∈ LinearMap.range (post φ A i) :=
    (generated_post_index φ A P f (generated φ A P f) i hi).mp le_rfl
  obtain ⟨a, ha⟩ := hmem
  have ha' : ∀ x, (a x).val = f x := by
    intro x
    have hx := congrArg (fun g : A.IntertwiningMap (P.comp φ) => g x) ha
    change i (a x) = f x at hx
    exact (hi (a x)).symm.trans hx
  have ha0 : a ≠ 0 := generated_lift_ne_zero φ A P f hf a ha'
  have hinji : Function.Injective i :=
    generated_inclusion_injective P (generated φ A P f) i hi
  have hpost : Function.Injective (post φ A i) := by
    intro u v huv
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    apply hinji
    have hx := congrArg (fun g : A.IntertwiningMap (P.comp φ) => g x) huv
    change i (u x) = i (v x) at hx
    exact hx
  have hle :
      finrank ℂ (A.IntertwiningMap ((generated φ A P f).toRepresentation.comp φ)) ≤
        finrank ℂ (A.IntertwiningMap (P.comp φ)) :=
    LinearMap.finrank_le_finrank_of_injective (f := post φ A i) hpost
  rw [hm] at hle
  have hpos :
      0 < finrank ℂ (A.IntertwiningMap ((generated φ A P f).toRepresentation.comp φ)) := by
    rw [finrank_pos_iff]
    exact ⟨⟨a, 0, ha0⟩⟩
  exact Nat.le_antisymm hle hpos

end BMSZ.Counting.JInduction
