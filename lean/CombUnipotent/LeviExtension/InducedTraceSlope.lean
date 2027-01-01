import CombUnipotent.Analysis.CompactVacuumJacobi
import Mathlib.Analysis.Complex.RealDeriv
import CombUnipotent.LeviExtension.InducedSectionJet

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter
open scoped Classical Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A complex derivative at base one gives the complex scalar difference quotient limit. -/
theorem section_complex_jet (f : ℝ → ℂ) (z : ℂ) (hf : HasDerivAt f z 0) (h0 : f 0 = 1) : sectionJet f 1 z := by
  have hfun : sectionSlope f 1 = fun t : ℝ => t⁻¹ • (f (0 + t) - f 0) := by
    funext t
    simp only [sectionSlope, zero_add, h0, Complex.real_smul,
      Complex.ofReal_inv, smul_eq_mul]
  unfold sectionJet
  rw [hfun]
  exact hf.tendsto_slope_zero

end BMSZ.Theory.LeviExtension
