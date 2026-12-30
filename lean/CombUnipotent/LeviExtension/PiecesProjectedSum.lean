import CombUnipotent.LeviExtension.LineEvaluation
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Compact covariance of truncation -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension.Columns Module

/-- Each finite truncation also commutes with the compact action. -/
theorem pieces_projected_sum {Y : Type} [AddCommGroup Y] [Module ℂ Y] (F : ℕ → End ℂ Y)
    {G : Type} (ρ : G → End ℂ Y) (hk : ∀ k n x, F n (ρ k x) = ρ k (F n x))
    (n : ℕ) (k : G) (x : Y) :
  (∑ i ∈ Finset.range n, F i : End ℂ Y) (ρ k x) =
        ρ k ((∑ i ∈ Finset.range n, F i : End ℂ Y) x) := by
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => hk k i x

end BMSZ.Theory.LeviExtension.CompactLift
