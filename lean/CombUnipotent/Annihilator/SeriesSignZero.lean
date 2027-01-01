import CombUnipotent.Annihilator.SeriesSignCube
import CombUnipotent.Annihilator.SeriesSignExtract

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]

/-- Reading an absent monomial vanishes even when other assignments repeat. -/
theorem cube_zero (A : Finset ι) (u : Finset κ) (F : κ → Finset ι) (w : κ → ℂ) (h : ∀ k ∈ u, F k ≠ A) : cubeRead A (fun s ↦ ∑ k ∈ u, w k * cubeWord (F k) s) = 0 := by
  rw [cube_extract]
  apply Finset.sum_eq_zero
  intro k hk
  rw [if_neg (Ne.symm (h k hk))]

end BMSZ.Counting.Continuation.AV.Packet
