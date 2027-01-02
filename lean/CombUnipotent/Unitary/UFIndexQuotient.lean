import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import CombUnipotent.Unitary.UFIndexIsometry
import CombUnipotent.Unitary.UFIndexIdentity

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter Set
open scoped Classical Topology InnerProductSpace

variable {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The scaled derivative on the first output sees the quotient of the two selected values. -/
theorem rayleigh_sequence_quotient (D : ℕ → V →ₗ[ℝ] V) (I : V →ₗᵢ[ℝ] V) (x : ℕ → V) (z : ℕ → V) (v : ℕ → V) (α : ℝ) (β : ℝ) (hα : 0 < α) (hx : Tendsto (fun n : ℕ => x n - α • v n) atTop (𝓝 0)) (hz : Tendsto (fun n : ℕ => z n - β • v n) atTop (𝓝 0)) (hd : Tendsto (fun n : ℕ => D n (x n) - I (z n)) atTop (𝓝 0)) : Tendsto (fun n : ℕ => D n (x n) - (β / α) • I (x n)) atTop (𝓝 0) := by
  have hIx : Tendsto (fun n : ℕ => I (x n - α • v n)) atTop (𝓝 0) :=
    rayleigh_sequence_isometry I (fun n : ℕ => x n - α • v n) hx
  have hIz : Tendsto (fun n : ℕ => I (z n - β • v n)) atTop (𝓝 0) :=
    rayleigh_sequence_isometry I (fun n : ℕ => z n - β • v n) hz
  have hc : Tendsto (fun _ : ℕ => β / α) atTop (𝓝 (β / α)) := tendsto_const_nhds
  have hscale : Tendsto (fun n : ℕ => (β / α) • I (x n - α • v n)) atTop (𝓝 0) := by
    simpa only [smul_zero] using hc.smul hIx
  have hadd : Tendsto (fun n : ℕ =>
      D n (x n) - I (z n) + I (z n - β • v n)) atTop (𝓝 0) := by
    simpa only [zero_add] using hd.add hIz
  have hfinal : Tendsto (fun n : ℕ =>
      D n (x n) - I (z n) + I (z n - β • v n) -
        (β / α) • I (x n - α • v n)) atTop (𝓝 0) := by
    simpa only [sub_zero] using hadd.sub hscale
  have heq : (fun n : ℕ => D n (x n) - (β / α) • I (x n)) =
      (fun n : ℕ =>
        D n (x n) - I (z n) + I (z n - β • v n) -
          (β / α) • I (x n - α • v n)) := by
    funext n
    exact rayleigh_sequence_identity (D n) I (x n) (z n) (v n) α β hα
  rw [heq]
  exact hfinal

end BMSZ.Theory.Paper.JAMS
