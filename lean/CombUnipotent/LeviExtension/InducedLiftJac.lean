import CombUnipotent.Analysis.OpenCellCompactIwasawaChange
import CombUnipotent.Theory.InducedUnitaryJacobian
import CombUnipotent.LeviExtension.InducedFibrePush
import CombUnipotent.LeviExtension.InducedFactorFull
import CombUnipotent.LeviExtension.InducedFactorValue
import CombUnipotent.LeviExtension.InducedLiftReal
import CombUnipotent.LeviExtension.InducedLiftBase
import CombUnipotent.LeviExtension.InducedLiftValue
import CombUnipotent.LeviExtension.InducedLiftMove

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory BMSZ.Analysis.Cutoff BMSZ.Analysis.OpenCell.Compact
open BMSZ.Theory.InducedUnitary
open scoped Classical NNReal ENNReal

variable {G Ω H : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
  [Group H] [MeasurableSpace H] [MeasurableMul H]
  {Q K : Subgroup G} [MeasurableSpace K] [MeasurableMul₂ K] [MeasurableInv K]
  {p : G → Ω} {δ : G → ℝ≥0} {μ : Measure K}

/-- The normalized compact integral with the actual algebraic factors. -/
theorem orbit_factor_jacobian (R : OrbitModel Q p K.subtype δ μ) [μ.IsMulLeftInvariant] [SFinite μ] (j : H →* K) (hr : ∀ k : K, k ∈ j.range ↔ (k : G) ∈ Q) (hj : Measurable j) (ν : Measure H) [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν] (q : G → Q) (c : G → K) (hf : ∀ x, (q x : G) * (c x : G) = x) (hl : ∀ h : K, (h : G) ∈ Q → ∀ x, c ((h : G) * x) = h * c x) (hc : ∀ g : G, Measurable (fun k : K => c ((k : G) * g))) (g : G) (f : K → ℝ) (hv : Measurable f) : (∫ k : K, (δ (q ((k : G) * g) : G) : ℝ) * f (c ((k : G) * g)) ∂μ) = ∫ k, f k ∂μ := by
  simp_rw [orbit_factor_modulus R q c hf]
  exact orbit_lift_integral R j hr hj ν g (fun k => c ((k : G) * g))
    (fun k => orbit_factor_projection R q c hf ((k : G) * g)) (hc g)
    (fun h k => orbit_factor_equivariance j hr c hl g h k) f hv

end BMSZ.Theory.LeviExtension
