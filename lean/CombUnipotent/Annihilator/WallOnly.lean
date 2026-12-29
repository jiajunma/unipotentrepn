import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Count

/-! # Only the live preimage can contribute to its wall label
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Translation
open scoped Classical

variable {I W : Type} (p q : W → I) (a : I → List I)

theorem unique_preimage (live : W → Prop) (hu : ∀ u v, live u → live v → q u = q v → u = v)
    (hk : ∀ u, ¬ live u → a (p u) = [])
    (hd : ∀ w, a (p w) = [] ∨ a (p w) = [q w]) (v : W)
    (hv : live v) (i : I) (hi : ∃ u, p u = i) (hm : q v ∈ a i) :
  i = p v := by
  rcases hi with ⟨u, hui⟩
  subst i
  have hlive : live u := by
    by_contra h
    rw [hk u h] at hm
    simp at hm
  have hqu : q u = q v := by
    rcases hd u with h | h
    · rw [h] at hm
      simp at hm
    · rw [h] at hm
      exact (List.mem_singleton.mp hm).symm
  exact congrArg p (hu u v hlive hv hqu)

end BMSZ.Counting.Continuation.AV.Translation
