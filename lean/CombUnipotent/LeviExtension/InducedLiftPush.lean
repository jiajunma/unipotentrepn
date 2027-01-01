import CombUnipotent.Analysis.OpenCellCompactIwasawaChange
import CombUnipotent.Theory.InducedUnitaryJacobian
import CombUnipotent.LeviExtension.InducedFibrePush
import CombUnipotent.LeviExtension.InducedFactorFull
import CombUnipotent.LeviExtension.InducedFactorValue
import CombUnipotent.LeviExtension.InducedLiftDensity
import CombUnipotent.LeviExtension.InducedLiftSame

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory BMSZ.Analysis.Cutoff BMSZ.Analysis.OpenCell.Compact
open BMSZ.Theory.InducedUnitary
open scoped Classical NNReal ENNReal

variable {G Ω H : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
  [Group H] [MeasurableSpace H] [MeasurableMul H]
  {Q K : Subgroup G} [MeasurableSpace K] [MeasurableMul₂ K] [MeasurableInv K]
  {p : G → Ω} {δ : G → ℝ≥0} {μ : Measure K}

/-- Transfer the pushforward to the chosen measurable equivariant lift. -/
theorem orbit_lift_push (R : OrbitModel Q p K.subtype δ μ) [μ.IsMulLeftInvariant] [SFinite μ] (j : H →* K) (hr : ∀ k : K, k ∈ j.range ↔ (k : G) ∈ Q) (hj : Measurable j) (ν : Measure H) [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν] (g : G) (T : K → K) (hp : ∀ k : K, p (T k : G) = p ((k : G) * g)) (ht : Measurable T) (he : ∀ h : H, ∀ k : K, T (j h * k) = j h * T k) (b : Change μ) (hb : ∀ k : K, p (b.move k : G) = p ((k : G) * g) ∧ b.jac k = (δ ((k : G) * g) : ℝ)) : Measure.map T (μ.withDensity fun k => ENNReal.ofReal (b.jac k)) = μ := by
  exact compact_fibre_push j hj ν μ T ht (fun k => ENNReal.ofReal (b.jac k))
    b.measJac.ennreal_ofReal he
    (fun h k => orbit_lift_density R j hr g b hb h k)
    b.move b.meas
    (fun k => orbit_lift_same R j hr g T hp b.move (fun k' => (hb k').1) k)
    b.push

end BMSZ.Theory.LeviExtension
