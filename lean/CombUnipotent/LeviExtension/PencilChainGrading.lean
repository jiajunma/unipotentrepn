import CombUnipotent.LeviExtension.PencilChainDiagonal
import CombUnipotent.LeviExtension.PencilChainAction
import CombUnipotent.LeviExtension.PencilChainLift
import CombUnipotent.LeviExtension.PencilChainDeformation

/-! # The lift is diagonal-grading odd -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (Q : ClassicalSpace V) (i : Fin n) (z : ℂ)

/-- The lift is diagonal-grading odd. -/
theorem pencil_chain_grading (Q : ClassicalSpace V) (i : Fin n) :
    ∀ x : Fin (n+1) → V, diag Q n (pencilChainLift i x) = -pencilChainLift i (diag Q n x) := by
  intro x
  have hE (y : Fin (n + 1) → V) :
      pencilChainLift i y = slot i.succ (y i.castSucc) :=
    pencil_chain_action i y
  have hslot_same (j : Fin (n + 1)) (v : V) : slot j v j = v := by
    simp [slot]
  have hslot_ne (j k : Fin (n + 1)) (v : V) (h : k ≠ j) :
      slot j v k = 0 := by
    simp [slot, h, Ne.symm h]
  funext k
  by_cases hk : k = i.succ
  · subst k
    rw [diag_eval, hE x, hslot_same i.succ (x i.castSucc),
      hE (diag Q n x), Pi.neg_apply,
      hslot_same i.succ ((diag Q n x) i.castSucc), diag_eval]
    simp only [Fin.val_succ, Fin.val_castSucc]
    rw [pow_succ, mul_neg_one, neg_smul]
  · have hki : k ≠ i.succ := hk
    rw [diag_eval, hE x,
      hslot_ne i.succ k (x i.castSucc) hki, map_zero, smul_zero,
      hE (diag Q n x), Pi.neg_apply,
      hslot_ne i.succ k ((diag Q n x) i.castSucc) hki, neg_zero]

end BMSZ.Theory.LeviExtension.Effective
