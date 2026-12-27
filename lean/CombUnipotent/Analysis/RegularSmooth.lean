import CombUnipotent.Analysis.Positive

/-! # Compact subgroup averaging of coefficients -/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] {K : Subgroup G} [MeasurableSpace K]

def smoothK (dk : Measure K) (κ : C(K,ℂ)) (f : G → ℂ) (x : G) : ℂ :=
  ∫ k : K, κ k * f ((k : G)⁻¹ * x) ∂dk

end BMSZ.Analysis.Positive
