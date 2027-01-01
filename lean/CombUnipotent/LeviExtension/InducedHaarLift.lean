import CombUnipotent.Analysis.OpenCellCompactIwasawaChange
import CombUnipotent.Theory.InducedUnitaryJacobian
import CombUnipotent.LeviExtension.InducedFactorUnique
import CombUnipotent.LeviExtension.InducedFactorChoose
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.MeasureTheory.Measure.Haar.Basic
import CombUnipotent.LeviExtension.InducedHaarFibre
import CombUnipotent.LeviExtension.InducedHaarRange
import CombUnipotent.LeviExtension.InducedHaarMeasurable
import CombUnipotent.LeviExtension.InducedLiftPrescribed

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory TopologicalSpace BMSZ.Analysis.OpenCell.Compact
open BMSZ.Analysis.OpenCell.Compact.Iwasawa BMSZ.Theory.InducedUnitary
open scoped Classical NNReal ENNReal

variable {G Ω : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
  {Q K : Subgroup G} {p : G → Ω} {δ : G → ℝ≥0}

/-- A continuous slice gives the decomposition directly from the flag and Haar data. -/
theorem slice_haar_decomposition [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [T2Space G] [WeaklyLocallyCompactSpace G] [CompactSpace K] [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω] (R : Flag Q p K.subtype δ) (dq : Measure Q) [dq.IsMulLeftInvariant] [SFinite dq] [IsFiniteMeasureOnCompacts dq] [dq.IsOpenPosMeasure] (hd : Modulus δ dq) (μ : Measure K) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] (dg : Measure G) [dg.IsMulLeftInvariant] [dg.IsMulRightInvariant] [SFinite dg] [IsFiniteMeasureOnCompacts dg] [dg.IsOpenPosMeasure] (S : Set G) (hu : ∀ s ∈ S, ∀ t ∈ S, s⁻¹ * t ∈ K → s = t) (hi : ∀ h : K, (h : G) ∈ Q → ∀ s ∈ S, (h : G) * s * (h : G)⁻¹ ∈ S) (hS : S ⊆ (Q : Set G)) (q : G → Q) (c : G → K) (hf : ∀ x, (q x : G) * (c x : G) = x) (hm : ∀ x, (q x : G) ∈ S) (hc : Continuous c) : (∃ D : Decomposition Q μ, D.q = q ∧ D.κ = c ∧ ∀ a : Q, D.δ a = (δ (a : G) : ℝ)) ∧ ∀ g : G, Function.Bijective (fun k : K => c ((k : G) * g)) := by
  obtain ⟨ν, hν, hprob⟩ := slice_fibre_probability R
  letI := hν
  letI := hprob
  letI : SecondCountableTopology K :=
    inferInstanceAs (SecondCountableTopology ↥(K : Set G))
  exact orbit_slice_decomposition (Iwasawa.Flag.model R hd μ dg)
    (Q.comap K.subtype).subtype
    (slice_fibre_range (Q := Q) (K := K))
    measurable_subtype_coe ν S hu hi hS q c hf hm
    (slice_compact_translate_measurable c hc)

end BMSZ.Theory.LeviExtension
