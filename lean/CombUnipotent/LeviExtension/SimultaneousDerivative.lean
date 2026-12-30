import CombUnipotent.LeviExtension.LineEvaluation
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Differentiation on a finite product -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension.Columns Module

/-- A simultaneous test differentiates as the sum of its scalar coordinate tests. -/
theorem simultaneous_derivative {X : Type} [AddCommGroup X] [Module ℂ X] {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : Dual ℂ (ι → X)) (A : ℂ → ι → X) (B : ι → X)
    (hf : ∀ x, f x = ∑ i, (f.comp (LinearMap.single ℂ (fun _ : ι ↦ X) i)) (x i))
    (hd : ∀ i (g : Dual ℂ X), HasDerivAt (fun z ↦ g (A z i)) (g (B i)) 0) :
  HasDerivAt (fun z ↦ f (A z)) (f B) 0 := by
  classical
  let d : ι → Dual ℂ X := fun i ↦ f.comp (LinearMap.single ℂ (fun _ : ι ↦ X) i)
  have h : (fun z ↦ f (A z)) = (fun z ↦ ∑ i, d i (A z i)) := by
    funext z
    exact hf (A z)
  rw [h, hf B]
  apply HasDerivAt.fun_sum
  intro i hi
  exact hd i (d i)

end BMSZ.Theory.LeviExtension.CompactLift
