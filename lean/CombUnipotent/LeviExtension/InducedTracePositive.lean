import CombUnipotent.Analysis.CompactVacuumJacobi
import Mathlib.Analysis.Complex.RealDeriv
import CombUnipotent.LeviExtension.InducedTraceJacobi
import CombUnipotent.LeviExtension.InducedTraceAtZero
import CombUnipotent.LeviExtension.InducedSectionJet

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter
open scoped Classical Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The determinant is positive on a neighborhood of the identity parameter. -/
theorem section_det_positive (M : ℝ → Matrix ι ι ℝ) (A : Matrix ι ι ℝ) (he : M 0 = 1)
    (hd : ∀ i j, HasDerivAt (fun s => M s i j) (A i j) 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (M t).det := by
  have hc : ContinuousAt (fun t : ℝ => ((M t).det : ℂ)) 0 :=
    (section_matrix_derivative M A he hd).continuousAt
  have hdet : ContinuousAt (fun t : ℝ => (M t).det) 0 := by
    have h := Filter.Tendsto.comp Complex.continuous_re.continuousAt hc
    change ContinuousAt (fun t : ℝ => (M t).det) 0 at h
    exact h
  have h1 : (M 0).det = 1 := by
    rw [he, Matrix.det_one]
  have hpos : (0 : ℝ) < (M 0).det := by
    rw [h1]
    exact zero_lt_one
  have hpre : (fun t : ℝ => (M t).det) ⁻¹' Set.Ioi (0 : ℝ) ∈ 𝓝 (0 : ℝ) :=
    hdet (isOpen_Ioi.mem_nhds (show (M 0).det ∈ Set.Ioi (0 : ℝ) from hpos))
  change (fun t : ℝ => (M t).det) ⁻¹' Set.Ioi (0 : ℝ) ∈ 𝓝 (0 : ℝ)
  exact hpre

end BMSZ.Theory.LeviExtension
