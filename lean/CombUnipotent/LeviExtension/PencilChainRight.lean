import CombUnipotent.LeviExtension.PencilChainAction
import CombUnipotent.LeviExtension.PencilChainLift
import CombUnipotent.LeviExtension.PencilChainDeformation

/-! # The pairing of x with the lift has a single surviving term -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (Q : ClassicalSpace V) (i : Fin n) (z : ℂ)

/-- The pairing of x with the lift has a single surviving term. -/
theorem pencil_chain_right (x y : Fin (n + 1) → V) : pairing Q n x (pencilChainLift i.rev y) = weight i.castSucc * Q.B (x i.castSucc) (y i.rev.castSucc) := by
  classical
  rw [pairing_apply, pencil_chain_action i.rev y]
  have hrev : (i.castSucc).rev = i.rev.succ := by
    apply Fin.ext
    have hi : i.val < n := i.isLt
    simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
    omega
  calc
    _ = weight i.castSucc * Q.B (x i.castSucc)
          ((slot i.rev.succ (y i.rev.castSucc)) (i.castSucc).rev) := by
      apply Finset.sum_eq_single i.castSucc
      · intro b _ hbi
        have h : b.rev ≠ i.rev.succ := by
          intro h'
          apply hbi
          have h'' := congrArg (fun k : Fin (n + 1) ↦ k.rev) (h'.trans hrev.symm)
          simpa using h''
        simp [slot, h, Ne.symm h]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    _ = _ := by simp [slot, hrev]

end BMSZ.Theory.LeviExtension.Effective
