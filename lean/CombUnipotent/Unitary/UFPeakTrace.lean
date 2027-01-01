import CombUnipotent.Unitary.UFPeakModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Module
open scoped Classical InnerProductSpace Topology

variable {K V ι : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The real part of the trace in a complex orthonormal basis. -/
theorem unitaryPeak_trace_re [Fintype ι] (T : V →ₗ[ℂ] V) (b : OrthonormalBasis ι ℂ V) :
    (LinearMap.trace ℂ V T).re = ∑ i : ι, (inner ℂ (b i) (T (b i))).re := by
  rw [LinearMap.trace_eq_sum_inner T b]
  exact map_sum Complex.reCLM (fun i : ι => inner ℂ (b i) (T (b i))) Finset.univ

end BMSZ.Theory.Paper.JAMS
