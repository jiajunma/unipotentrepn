import CombUnipotent.LeviExtension.PencilChainAction
import CombUnipotent.LeviExtension.PencilChainLift
import CombUnipotent.LeviExtension.PencilChainDeformation

/-! # The left lift pairing has one surviving summand -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (Q : ClassicalSpace V) (i : Fin n) (z : ℂ)

/-- The left lift pairing has one surviving summand. -/
theorem pencil_chain_left {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (Q : ClassicalSpace V) (i : Fin n) :
    ∀ x y : Fin (n + 1) → V,
      pairing Q n (pencilChainLift i x) y =
        weight i.succ * Q.B (x i.castSucc) (y i.rev.castSucc) := by
  intro x y
  have horient : (i.succ).rev = i.rev.castSucc := by
    have hi : i.val < n := i.isLt
    apply Fin.ext
    simp [Fin.val_rev] <;> omega
  have hs : ∀ k : Fin (n + 1),
      (pencilChainLift i x) k =
        if k = i.succ then x i.castSucc else 0 := by
    intro k
    rw [pencil_chain_action]
    by_cases h : k = i.succ
    · subst k
      simp [slot]
    · have h' : i.succ ≠ k := Ne.symm h
      simp [slot, h, h']
  rw [pairing_apply]
  rw [Finset.sum_eq_single i.succ]
  · rw [hs i.succ]
    simp [horient]
  · intro b _ hb
    rw [hs b]
    simp [hb]
  · simp

end BMSZ.Theory.LeviExtension.Effective
