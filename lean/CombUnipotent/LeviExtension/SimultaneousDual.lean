import CombUnipotent.LeviExtension.LineEvaluation
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Expansion of a functional on a finite product -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension.Columns Module

/-- Write any test functional as a finite sum of coordinate functionals. -/
theorem simultaneous_dual {X : Type} [AddCommGroup X] [Module ℂ X] {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : Dual ℂ (ι → X)) (x : ι → X) :
  f x = ∑ i, (f.comp (LinearMap.single ℂ (fun _ : ι ↦ X) i)) (x i) := by
  have hx : (∑ i, LinearMap.single ℂ (fun _ : ι ↦ X) i (x i)) = x := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [LinearMap.single_apply]
    · intro i _ hij
      have hji := Ne.symm hij
      simp [LinearMap.single_apply, Pi.single_eq_of_ne hji]
    · simp
  have h := congrArg f hx.symm
  rw [map_sum] at h
  exact h

end BMSZ.Theory.LeviExtension.CompactLift
