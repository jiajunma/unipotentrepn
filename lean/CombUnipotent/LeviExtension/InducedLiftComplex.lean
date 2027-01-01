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

/-- The same lift preserves the two weighted section pairing. -/
theorem orbit_lift_pairing (R : OrbitModel Q p K.subtype δ μ) [μ.IsMulLeftInvariant] [SFinite μ] (j : H →* K) (hr : ∀ k : K, k ∈ j.range ↔ (k : G) ∈ Q) (hj : Measurable j) (ν : Measure H) [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν] (g : G) (T : K → K) (hp : ∀ k : K, p (T k : G) = p ((k : G) * g)) (ht : Measurable T) (he : ∀ h : H, ∀ k : K, T (j h * k) = j h * T k) (ρ σ : K → ℂ) (hρ : ∀ k : K, ρ k * σ k = ((δ ((k : G) * g) : ℝ) : ℂ)) (u v : K → ℂ) (hu : Measurable u) (hv : Measurable v) : pairing μ (translate ρ T u) (translate σ T v) = pairing μ u v := by
  obtain ⟨b, hb, hbjac⟩ := orbit_lift_change R j hr hj ν g T hp ht he
  rw [← hb]
  refine BMSZ.Analysis.Cutoff.pairing_invariant b ρ σ ?_ hu hv
  intro k
  rw [hbjac k]
  exact hρ k

end BMSZ.Theory.LeviExtension
