import CombUnipotent.Analysis.OpenCellCompactIwasawaChange
import CombUnipotent.Theory.InducedUnitaryJacobian
import CombUnipotent.LeviExtension.InducedFibrePush
import CombUnipotent.LeviExtension.InducedFactorFull
import CombUnipotent.LeviExtension.InducedFactorValue
import CombUnipotent.LeviExtension.InducedLiftPush

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory BMSZ.Analysis.Cutoff BMSZ.Analysis.OpenCell.Compact
open BMSZ.Theory.InducedUnitary
open scoped Classical NNReal ENNReal

variable {G Ω H : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
  [Group H] [MeasurableSpace H] [MeasurableMul H]
  {Q K : Subgroup G} [MeasurableSpace K] [MeasurableMul₂ K] [MeasurableInv K]
  {p : G → Ω} {δ : G → ℝ≥0} {μ : Measure K}

/-- Construct a change with the prescribed lift and modulus. -/
theorem orbit_lift_change (R : OrbitModel Q p K.subtype δ μ) [μ.IsMulLeftInvariant] [SFinite μ] (j : H →* K) (hr : ∀ k : K, k ∈ j.range ↔ (k : G) ∈ Q) (hj : Measurable j) (ν : Measure H) [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν] (g : G) (T : K → K) (hp : ∀ k : K, p (T k : G) = p ((k : G) * g)) (ht : Measurable T) (he : ∀ h : H, ∀ k : K, T (j h * k) = j h * T k) : ∃ b : Change μ, b.move = T ∧ ∀ k : K, b.jac k = (δ ((k : G) * g) : ℝ) := by
  obtain ⟨b, hb⟩ := R.jacobian g
  have hpush : Measure.map T (μ.withDensity fun k => ENNReal.ofReal (b.jac k)) = μ :=
    orbit_lift_push R j hr hj ν g T hp ht he b hb
  exact ⟨{ move := T, jac := b.jac, meas := ht, measJac := b.measJac, pos := b.pos, push := hpush }, rfl, fun k => (hb k).2⟩

end BMSZ.Theory.LeviExtension
