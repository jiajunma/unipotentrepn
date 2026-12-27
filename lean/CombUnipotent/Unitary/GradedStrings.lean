import CombUnipotent.Unitary.GradedSpace
import CombUnipotent.Unitary.StringRealization

/-! # Grade every string by alternating the grade of its generating slot -/

noncomputable section

namespace BMSZ.TypeA.Induction.Graded
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {T : Module.End ℂ V} {N : Module.End ℂ W} {F E : SYD} {xs : DualPart}

open StringSpace
variable {l : ℕ} (M : Fin l → RowModel) (C : ∀ i, Sides (M i).V)

def chain (S : Sides V) (n : ℕ) : Sides (Fin (n+1) → V) where
  p b := OrthogonalFamily.sumMap (fun j ↦ S.p (move (n-j.val) b))
  same b x := by funext j; exact S.same _ _
  other b x := by
    funext j
    change S.p (move (n-j.val) (!b)) (S.p (move (n-j.val) b) (x j)) = 0
    rw [move_flip,S.other]
  sum x := by
    funext j
    change S.p (move (n-j.val) true) (x j) + S.p (move (n-j.val) false) (x j) = x j
    unfold move
    split
    · exact S.sum _
    · rw [add_comm]
      exact S.sum _

theorem chain_odd (S : Sides V) (n : ℕ) : Reverses (chain S n) (shift n) := by
  intro b x
  funext j
  change S.p (move (n-j.val) (!b)) (shift n x j) = shift n ((chain S n).p b x) j
  cases j using Fin.lastCases with
  | last => rw [StringSpace.last,StringSpace.last,map_zero]
  | cast j =>
    rw [StringSpace.cast,StringSpace.cast]
    change S.p (move (n-j.val) (!b)) (x j.succ) =
      S.p (move (n-(j.val+1)) b) (x j.succ)
    rw [show n-j.val = n-(j.val+1)+1 by omega,move_succ,move_flip,Bool.not_not]

theorem chain_slot (S : Sides V) (n : ℕ) (b : Bool) (x : V) :
    (chain S n).p b (slot (Fin.last n) x) = slot (Fin.last n) (S.p b x) := by
  funext j
  change S.p (move (n-j.val) b) (slot (Fin.last n) x j) = _
  by_cases hj : j = Fin.last n
  · subst j
    simp [slot,move]
  · simp [slot,Pi.single_eq_of_ne hj]

def grading : Sides (String.space M) where
  p b := OrthogonalFamily.sumMap (fun i ↦ (chain (C i) i.val).p b)
  same b x := by funext i; exact (chain (C i) i.val).same b _
  other b x := by funext i; exact (chain (C i) i.val).other b _
  sum x := by funext i; exact (chain (C i) i.val).sum _

theorem grading_odd : Reverses (grading M C) (String.X M) := by
  intro b x
  funext i
  exact chain_odd (C i) i.val b _

theorem grading_head (i : Fin l) (b : Bool) (x : (M i).V) :
    (grading M C).p b (String.bottom M i x) = String.bottom M i ((C i).p b x) := by
  funext j
  change (chain (C j) j.val).p b (String.bottom M i x j) = _
  by_cases hj : j = i
  · subst j
    simp [String.bottom,chain_slot]
  · simp [String.bottom,Pi.single_eq_of_ne hj]

end BMSZ.TypeA.Induction.Graded
