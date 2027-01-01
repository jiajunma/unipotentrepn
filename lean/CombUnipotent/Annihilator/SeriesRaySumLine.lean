import CombUnipotent.Annihilator.SeriesRayOperators
import CombUnipotent.Annihilator.SeriesRayAtomDerivative

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000

/-- Differentiate a finite exponential sum along one axis. -/
theorem ray_sum_line (i : ι)
    (S : Finset κ)
    (x : κ → ι → ℝ)
    (c : κ → ℂ)
    (u : ι → ℝ)
    (t : ℝ) :
    HasDerivAt (fun t ↦ rayExpSum S x c (rayShift i u t))
      (rayExpSum S x (fun j ↦ c j * (x j i : ℂ)) (rayShift i u t)) t := by
  simp only [rayExpSum]
  apply HasDerivAt.fun_sum (u := S)
    (A := fun j w ↦ rayAtom (x j) (c j) (rayShift i u w))
    (A' := fun j ↦ rayAtom (x j) (c j * (x j i : ℂ)) (rayShift i u t))
  intro j hj
  exact ray_atom_derivative i (x j) (c j) u t

end BMSZ.Counting.Continuation.AV.Packet
