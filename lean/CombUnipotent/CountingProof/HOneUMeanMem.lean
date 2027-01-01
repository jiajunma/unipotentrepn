import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.Specht.StripAverage
import CombUnipotent.JInduction.Central
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- Pointwise mean of vectors in a submodule. -/
theorem regular_mean_mem [Fintype W] (U : Submodule ℂ (W → ℂ)) (f : W → W → ℂ) (hf : ∀ s, f s ∈ U) : (fun x => mean (fun s => f s x)) ∈ U := by
  have heq : (fun x => mean (fun s => f s x)) =
      (Nat.card W : ℂ)⁻¹ • (∑ s, f s) := by
    funext x
    simp only [mean_eq, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [heq]
  exact U.smul_mem _ (U.sum_mem fun s _ => hf s)

end BMSZ.Counting.Hecke
