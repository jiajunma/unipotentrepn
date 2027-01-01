import CombUnipotent.Analysis.OpenCellCompactIwasawaChange
import CombUnipotent.Theory.InducedUnitaryJacobian
import CombUnipotent.LeviExtension.InducedFibrePush
import CombUnipotent.LeviExtension.InducedFactorFull
import CombUnipotent.LeviExtension.InducedFactorValue
import CombUnipotent.LeviExtension.InducedLiftCharacter
import CombUnipotent.LeviExtension.InducedLiftJac

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory BMSZ.Analysis.Cutoff BMSZ.Analysis.OpenCell.Compact
open BMSZ.Theory.InducedUnitary
open scoped Classical NNReal ENNReal

variable {G Ω H : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
  [Group H] [MeasurableSpace H] [MeasurableMul H]
  {Q K : Subgroup G} [MeasurableSpace K] [MeasurableMul₂ K] [MeasurableInv K]
  {p : G → Ω} {δ : G → ℝ≥0} {μ : Measure K}

/-- The normalized decomposition uses the prescribed equivariant compact factor. -/
theorem prescribed_decomposition [BorelSpace K] (R : OrbitModel Q p K.subtype δ μ) [μ.IsMulLeftInvariant] [SFinite μ] (j : H →* K) (hr : ∀ k : K, k ∈ j.range ↔ (k : G) ∈ Q) (hj : Measurable j) (ν : Measure H) [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν] (q : G → Q) (c : G → K) (hf : ∀ x, (q x : G) * (c x : G) = x) (hl : ∀ h : K, (h : G) ∈ Q → ∀ x, c ((h : G) * x) = h * c x) (hc : ∀ g : G, Measurable (fun k : K => c ((k : G) * g))) : ∃ D : Decomposition Q μ, D.q = q ∧ D.κ = c ∧ ∀ a : Q, D.δ a = (δ (a : G) : ℝ) := by
  obtain ⟨χ, hχ, hpos⟩ := orbit_factor_character R
  refine ⟨{ δ := χ, positive := hpos, q := q, κ := c, factor := hf, jac := ?_ }, rfl, rfl, hχ⟩
  intro g f hfc
  simp only [hχ]
  exact orbit_factor_jacobian R j hr hj ν q c hf hl hc g f hfc.measurable

end BMSZ.Theory.LeviExtension
