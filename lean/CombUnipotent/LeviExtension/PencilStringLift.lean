import CombUnipotent.LeviExtension.PencilChainAction
import CombUnipotent.LeviExtension.PencilChainLift
import CombUnipotent.LeviExtension.PencilChainDeformation

/-! # The lift either lands above j or vanishes -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (i : Fin n) (z : ℂ) (H : Submodule ℂ (Fin (n+1) → V))

/-- The lift either lands above j or vanishes. -/
theorem pencil_string_lift (j : Fin (n+1)) (ha : ∀ l : Fin (n+1), j < l → ∀ v : V, slot l v ∈ H) : ∀ v : V, pencilChainLift i (slot j v) ∈ H := by
  intro v
  rw [pencil_chain_action i]
  by_cases h : j = i.castSucc
  · subst j
    have hval : (slot i.castSucc v) i.castSucc = v := by
      simp [slot]
    have hlt : i.castSucc < i.succ := by
      change i.val < i.val + 1
      exact Nat.lt_succ_self i.val
    rw [hval]
    exact ha i.succ hlt v
  · have hval : (slot j v) i.castSucc = 0 := by
      simp [slot, h, Ne.symm h]
    rw [hval, map_zero]
    exact H.zero_mem

end BMSZ.Theory.LeviExtension.Effective
