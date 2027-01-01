import CombUnipotent.Analysis.OpenCellCompactIwasawaChange
import CombUnipotent.Theory.InducedUnitaryJacobian
import CombUnipotent.LeviExtension.InducedFibrePush
import CombUnipotent.LeviExtension.InducedFactorFull
import CombUnipotent.LeviExtension.InducedFactorValue
import CombUnipotent.LeviExtension.InducedLiftChange

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory BMSZ.Analysis.Cutoff BMSZ.Analysis.OpenCell.Compact
open BMSZ.Theory.InducedUnitary
open scoped Classical NNReal ENNReal

variable {G Ω H : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
  [Group H] [MeasurableSpace H] [MeasurableMul H]
  {Q K : Subgroup G} [MeasurableSpace K] [MeasurableMul₂ K] [MeasurableInv K]
  {p : G → Ω} {δ : G → ℝ≥0} {μ : Measure K}

/-- The real integral identity holds for the prescribed lift. -/
theorem orbit_lift_integral (R : OrbitModel Q p K.subtype δ μ) [μ.IsMulLeftInvariant] [SFinite μ] (j : H →* K) (hr : ∀ k : K, k ∈ j.range ↔ (k : G) ∈ Q) (hj : Measurable j) (ν : Measure H) [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν] (g : G) (T : K → K) (hp : ∀ k : K, p (T k : G) = p ((k : G) * g)) (ht : Measurable T) (he : ∀ h : H, ∀ k : K, T (j h * k) = j h * T k) (f : K → ℝ) (hf : Measurable f) : (∫ k : K, (δ ((k : G) * g) : ℝ) * f (T k) ∂μ) = ∫ k, f k ∂μ := by
  obtain ⟨b, hmove, hjac⟩ := orbit_lift_change R j hr hj ν g T hp ht he
  have hjac' : b.jac = fun k : K => (δ ((k : G) * g) : ℝ) := funext hjac
  have h := BMSZ.Theory.InducedUnitary.Transversal.integral b f hf
  rw [hmove, hjac'] at h
  exact h

end BMSZ.Theory.LeviExtension
