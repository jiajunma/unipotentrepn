import CombUnipotent.JInduction.JGenerateOnce
import CombUnipotent.JInduction.JGenerateLower
import CombUnipotent.JInduction.GeneratedModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath SignedPerm OAI.Saxl
open scoped Classical MonoidAlgebra

variable {H G U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The actual generated representation first occurs once in the same degree. -/
theorem generated_first [FiniteDimensional ℂ U] (φ : H →* G) (A : Representation ℂ H U) {E : ℕ → Type} [∀ n, AddCommGroup (E n)] [∀ n, Module ℂ (E n)] [∀ n, FiniteDimensional ℂ (E n)] (P : ∀ n, Representation ℂ G (E n)) (d : ℕ) (hm : First (fun n => finrank ℂ (A.IntertwiningMap ((P n).comp φ))) d) (f : A.IntertwiningMap ((P d).comp φ)) (hf : f ≠ 0) : First (fun n => finrank ℂ ((generated φ A (P d) f).toRepresentation.IntertwiningMap (P n))) d := by
  intro e he
  by_cases h : e = d
  · subst e
    rw [if_pos rfl]
    exact generated_ambient_once φ A (P d) f hf hm.at_degree
  · rw [if_neg h]
    apply generated_no_occurrence φ A (P d) f (P e)
    simpa only [if_neg h] using hm e he

end BMSZ.Counting.JInduction
