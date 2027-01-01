import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.Specht.StripAverage
import CombUnipotent.JInduction.Central
import CombUnipotent.CountingProof.HOneUMeanMem
import CombUnipotent.CountingProof.HOneUTurn
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- The mean of all conjugate translates stays in a stable submodule. -/
theorem regular_conjugates_mem [Fintype W] (U : Submodule ℂ (W → ℂ)) (hU : BiStable U) (u : W → ℂ) (hu : u ∈ U) (a : W) :
    (fun x => mean (fun s : W => u (s * x * s⁻¹ * a))) ∈ U := by
  refine regular_mean_mem U (fun s x => u (s * x * s⁻¹ * a)) ?_
  intro s
  have heq : (fun x => u (s * x * s⁻¹ * a)) =
      doubleAction W (s⁻¹, s⁻¹ * a) u := by
    funext x
    exact (doubleAction_conjugate s a u x).symm
  rw [heq]
  exact hU (s⁻¹, s⁻¹ * a) u hu

end BMSZ.Counting.Hecke
