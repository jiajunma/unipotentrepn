import CombUnipotent.JInduction.JGenerateIndex
import CombUnipotent.JInduction.JGenerateFactor
import CombUnipotent.JInduction.JGenerateExt
import CombUnipotent.JInduction.GeneratedModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath SignedPerm OAI.Saxl
open scoped Classical MonoidAlgebra

variable {H G U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- All maps to the ambient space are scalar multiples of inclusion. -/
theorem generated_map_scalar [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] (φ : H →* G) (A : Representation ℂ H U) (P : Representation ℂ G V) (f : A.IntertwiningMap (P.comp φ)) (hf : f ≠ 0) (hm : finrank ℂ (A.IntertwiningMap (P.comp φ)) = 1) (i : (generated φ A P f).toRepresentation.IntertwiningMap P) (hi : ∀ x, i x = x.val) (L : (generated φ A P f).toRepresentation.IntertwiningMap P) : ∃ c : ℂ, c • i = L := by
  have hmem : f ∈ LinearMap.range (post φ A i) :=
    (generated_post_index φ A P f (generated φ A P f) i hi).mp le_rfl
  obtain ⟨a, ha⟩ := hmem
  have hax : ∀ x, i (a x) = f x := by
    intro x
    have h := congrArg (fun g : A.IntertwiningMap (P.comp φ) => g x) ha
    change i (a x) = f x at h
    exact h
  have ha_val : ∀ x, (a x).val = f x := by
    intro x
    exact (hi (a x)).symm.trans (hax x)
  obtain ⟨c, hc⟩ :=
    (finrank_eq_one_iff_of_ne_zero' f hf).mp hm (post φ A L a)
  refine ⟨c, generated_map_ext (Z := V) φ A P f a ha_val P (c • i) L ?_⟩
  intro x
  have hcx : c • f x = L (a x) := by
    have h := congrArg (fun g : A.IntertwiningMap (P.comp φ) => g x) hc
    change c • f x = L (a x) at h
    exact h
  change c • i (a x) = L (a x)
  rw [hax x]
  exact hcx

end BMSZ.Counting.JInduction
