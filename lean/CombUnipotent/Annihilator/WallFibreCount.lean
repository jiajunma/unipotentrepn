import CombUnipotent.Annihilator.WallKill
import CombUnipotent.Annihilator.WallPreimage
import CombUnipotent.Annihilator.WallOnly
import CombUnipotent.Annihilator.ClassExpansion

/-! # A subrow in the same fibre selects one column of the whole matrix
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Translation
open Module Wall
open scoped Classical

variable {I W : Type} (p q : W → I) (s t : W → List I) (a : I → List I)

theorem fibre_count (live : W → Prop)
    (ht : ∀ w, q w ∈ t w) (hs : ∀ w i, i ∈ s w → ∃ u, p u = i)
    (ha : ∀ w, ((s w).flatMap a).Perm (t w))
    (hd : ∀ w, a (p w) = [] ∨ a (p w) = [q w])
    (hu : ∀ u v, live u → live v → q u = q v → u = v)
    (he : ∀ w, ¬ live w → ∃ z, t w = t z ∧
      ∃ l : List I, (s w).Perm (p w :: (l ++ s z)))
    (v : W) (hv : live v) (u : W) :
    (t u).count (q v) = (s u).count (p v) := by
  have hk (w : W) (hw : ¬ live w) : a (p w) = [] := by
    obtain ⟨z, hz, l, hl⟩ := he w hw
    exact kill_head p s t a ha w z hz l hl
  have hv' : a (p v) = [q v] := by
    obtain ⟨w, hw, hw'⟩ := active_preimage p q s t a ht hs ha hd v
    have hw'' : live w := by
      by_contra h
      rw [hk w h] at hw'
      contradiction
    rwa [← hu w v hw'' hv hw]
  rw [← (ha u).count_eq]
  apply flat_count
  intro i hi
  by_cases h : i = p v
  · simp [h, hv']
  · have hn : q v ∉ a i :=
      fun hm ↦ h (unique_preimage p q a live hu hk hd v hv i (hs u i hi) hm)
    simp [h, List.count_eq_zero_of_not_mem hn]

end BMSZ.Counting.Continuation.AV.Translation
