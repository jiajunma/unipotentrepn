import CombUnipotent.LeviExtension.PencilChainSource
import CombUnipotent.LeviExtension.PencilChainAction
import CombUnipotent.LeviExtension.PencilChainLift
import CombUnipotent.LeviExtension.PencilChainDeformation

/-! # Evaluate the shifted last slot and its image under pencilChainLift -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (i : Fin n) (z : ℂ) (v : V)

/-- Evaluate the shifted last slot and its image under pencilChainLift. -/
theorem pencil_chain_entry (i : Fin n) (v : V) (m : ℕ) (hm : m ≤ n) : pencilChainLift i ((shift n ^ m) (slot (Fin.last n) v)) = if m = n - i.val then slot i.succ v else 0 := by
  have hi : i.val < n := i.isLt
  rw [pencil_chain_source (v := v) (m := m) (hm := hm), pencil_chain_action i]
  by_cases H : m = n - i.val
  · have hval : n - m = i.val := by omega
    have hk :
        (⟨n - m, Nat.lt_succ_of_le (Nat.sub_le n m)⟩ : Fin (n + 1)) =
          i.castSucc := by
      apply Fin.ext
      simpa using hval
    rw [if_pos H, hk]
    simp [slot]
  · have hval : n - m ≠ i.val := by
      intro h
      apply H
      omega
    have hk :
        (⟨n - m, Nat.lt_succ_of_le (Nat.sub_le n m)⟩ : Fin (n + 1)) ≠
          i.castSucc := by
      intro h
      apply hval
      have h' := congrArg Fin.val h
      simpa using h'
    simp [slot, hk, H]

end BMSZ.Theory.LeviExtension.Effective
