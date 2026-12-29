import CombUnipotent.Annihilator.LayerIntersection

/-! # Jordan–Hölder permutations for labelled composition series
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Composition
open Module Wall
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R] {M : Fibre R}
    {I : Type} {A : I → Fibre R} {V W : Submodule ℂ M.V} {l m : List I}

/-- Move a prescribed simple quotient to the last position. The proof gives
a series of its actual kernel, including in the case of repeated labels. -/
theorem move_last (hs : ∀ i, (A i).Simple)
    (hd : ∀ i j, Equivalent (A i) (A j) → i = j)
    (s : Series M A V l) {j : I} (hw : W ≤ V) (g : Factor M (A j) W V) :
    ∃ m, Series M A W m ∧ l.Perm (m ++ [j]) := by
  induction s generalizing W with
  | nil => exact (proper g (hs j).1 bot_le).elim
  | @add U V l i prev hu f ih =>
    by_cases he : U = W
    · subst W
      obtain rfl := hd i j (same_kernel f g)
      exact ⟨l, prev, List.Perm.refl _⟩
    have hn : ¬ U ≤ W := fun h ↦ he (nested f g (hs i) (hs j) hw h)
    have hn' : ¬ W ≤ U := fun h ↦ he (nested g f (hs j) (hs i) hu h).symm
    let u := restrictFactor g (hs j) hu (kernel_stable f hu) hn
    let w := restrictFactor f (hs i) hw (kernel_stable g hw) hn'
    obtain ⟨k, sk, pk⟩ := ih inf_le_right u
    rw [inf_comm] at sk
    refine ⟨k ++ [i], .add sk inf_le_right w, (pk.append_right [i]).trans ?_⟩
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left k (List.Perm.swap i j [])

/-- Every two labelled composition series of the same stable subspace
give the same multiset of labels. -/
theorem perm (hs : ∀ i, (A i).Simple)
    (hd : ∀ i j, Equivalent (A i) (A j) → i = j)
    (s : Series M A V l) (t : Series M A V m) : l.Perm m := by
  induction t generalizing l with
  | nil =>
    cases s with
    | nil => exact .nil
    | @add _ _ _ i _ _ f => exact (proper f (hs i).1 bot_le).elim
  | @add U V m i _ h f ih =>
    obtain ⟨k, sk, pk⟩ := move_last hs hd s h f
    exact pk.trans ((ih sk).append_right [i])

end BMSZ.Counting.Continuation.AV.Composition
