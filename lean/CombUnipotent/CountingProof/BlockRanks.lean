import CombUnipotent.CountingProof.ParityModels
import CombUnipotent.CountingProof.BlockFrame
import CombUnipotent.CountingProof.ParitySize

/-! # The ranks in (6.12) exist for every triple
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots BMSZ.Orbit TypeA Diagonal
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

variable {r : ℕ} {f : Family} {V : Type*}
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {D : Model r f V} (A : Triple D)

theorem block_ranks : ∃ m n : ℕ, m+n = r ∧ BlockRanks A m n := by
  have hs := (blockSum A).finrank_eq.trans D.size
  rw [finrank_prod] at hs
  have hb (h : goodBit r f = 1) : finrank ℂ (badBlock A) % 2 = 0 := by
    rw [badBlock, h]
    exact Neutral.parity_size (operators A)
  have hg (h : goodBit r f = 0) : finrank ℂ (goodBlock A) % 2 = 0 := by
    rw [goodBlock, h]
    exact Neutral.parity_size (operators A)
  cases f with
  | classical s =>
    refine ⟨finrank ℂ (badBlock A) / 2, finrank ℂ (goodBlock A) / 2, ?_⟩
    cases s <;>
      simp [BlockRanks, dimension, goodFamily, badFamily, Standard.badKind,
        goodBit, DualPart.oddRows, root] at hs hb hg ⊢ <;> omega
  | AH =>
    refine ⟨_, _, hs, rfl, rfl, fun he ↦ ?_⟩
    have hq := D.quaternionic he
    have h := hg rfl
    change finrank ℂ (badBlock A) + finrank ℂ (goodBlock A) = r at hs
    omega
  | A =>
    refine ⟨_, _, hs, ?_⟩
    by_cases h : r % 2 = 1 <;> simp [BlockRanks, dimension, goodFamily, badFamily, h]
  | cover =>
    refine ⟨_, _, hs, ?_⟩
    by_cases h : r % 2 = 1 <;> simp [BlockRanks, dimension, goodFamily, badFamily, h]
  | AR => exact ⟨_, _, hs, rfl, rfl, by simp⟩

end BMSZ.Counting.DualGroup
