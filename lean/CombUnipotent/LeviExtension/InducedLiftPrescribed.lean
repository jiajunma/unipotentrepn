import CombUnipotent.Analysis.OpenCellCompactIwasawaChange
import CombUnipotent.Theory.InducedUnitaryJacobian
import CombUnipotent.LeviExtension.InducedFibrePush
import CombUnipotent.LeviExtension.InducedFactorFull
import CombUnipotent.LeviExtension.InducedFactorValue
import CombUnipotent.LeviExtension.InducedLiftDecomposition
import CombUnipotent.LeviExtension.InducedLiftSlice
import CombUnipotent.LeviExtension.InducedLiftBij

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory BMSZ.Analysis.Cutoff BMSZ.Analysis.OpenCell.Compact
open BMSZ.Theory.InducedUnitary
open scoped Classical NNReal ENNReal

variable {G Ω H : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
  [Group H] [MeasurableSpace H] [MeasurableMul H]
  {Q K : Subgroup G} [MeasurableSpace K] [MeasurableMul₂ K] [MeasurableInv K]
  {p : G → Ω} {δ : G → ℝ≥0} {μ : Measure K}

/-- The chosen slice gives a normalized induction decomposition and bijections on the full compact group. -/
theorem orbit_slice_decomposition [BorelSpace K] (R : OrbitModel Q p K.subtype δ μ) [μ.IsMulLeftInvariant] [SFinite μ] (j : H →* K) (hr : ∀ k : K, k ∈ j.range ↔ (k : G) ∈ Q) (hj : Measurable j) (ν : Measure H) [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν] (S : Set G) (hu : ∀ s ∈ S, ∀ t ∈ S, s⁻¹ * t ∈ K → s = t) (hi : ∀ h : K, (h : G) ∈ Q → ∀ s ∈ S, (h : G) * s * (h : G)⁻¹ ∈ S) (hS : S ⊆ (Q : Set G)) (q : G → Q) (c : G → K) (hf : ∀ x, (q x : G) * (c x : G) = x) (hm : ∀ x, (q x : G) ∈ S) (hc : ∀ g : G, Measurable (fun k : K => c ((k : G) * g))) : (∃ D : Decomposition Q μ, D.q = q ∧ D.κ = c ∧ ∀ a : Q, D.δ a = (δ (a : G) : ℝ)) ∧ ∀ g : G, Function.Bijective (fun k : K => c ((k : G) * g)) := by
  constructor
  · exact prescribed_decomposition R j hr hj ν q c hf
      (orbit_slice_equivariant S hu hi q c hf hm) hc
  · exact fun g => orbit_slice_bijective R S hu hi hS q c hf hm g

end BMSZ.Theory.LeviExtension
