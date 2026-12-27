import CombUnipotent.Analysis.OpenCellCompactOrbitDescent

/-! # The compact and middle Haar factors in the open-orbit measure -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal
variable {J K Ω : Type*} [Group J] [Group K] [TopologicalSpace J] [TopologicalSpace K]
  [TopologicalSpace Ω] [MeasurableSpace K]
  {P : Subgroup J} {p : J → Ω} {i : K →* J} {δ : J → ℝ≥0} {dk : Measure K}
variable {G H X : Type*} [Group G] [Group H] [Group X]
  {a : G →* J} {b : H →* J} {m : G →* H} {j : X →* H}
variable [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup X] [IsTopologicalGroup J]
  (R : OrbitModel P p i δ dk) (D : Double P δ a b m)
  (ha : Continuous a) (hb : Continuous b) (hj : Continuous j)
  (h : SmallStabilizer P a b j)
include R D h ha hb hj
variable [MeasurableSpace Ω] [BorelSpace Ω] [T2Space Ω]
  [MeasurableSpace G] [MeasurableSpace X] [BorelSpace G] [BorelSpace X]
  [SecondCountableTopology G] [SigmaCompactSpace G] [CompactSpace X]
  [BorelSpace K] [SecondCountableTopology K]
  {ν : Measure X} {μ : Measure G}
  [ν.IsInvInvariant] [μ.IsInvInvariant] [ν.IsMulLeftInvariant] [μ.IsMulLeftInvariant]
  [IsFiniteMeasure ν] [SigmaFinite μ] [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]

omit R D h ha hb hj [IsTopologicalGroup G] [TopologicalSpace G] [BorelSpace G]
  [SecondCountableTopology G] [SigmaCompactSpace G] [SigmaFinite μ] in
theorem right_invariant [MeasurableMul G] [MeasurableInv G] : μ.IsMulRightInvariant := by
  constructor
  intro x
  have e : (Inv.inv ∘ (fun g ↦ x⁻¹ * g) ∘ Inv.inv) = (fun g ↦ g*x) := by
    ext g; simp [mul_inv_rev]
  rw [← e]
  exact ((Measure.measurePreserving_inv μ).comp
    ((measurePreserving_mul_left μ x⁻¹).comp (Measure.measurePreserving_inv μ))).map_eq

theorem orbit_push
    (hf : ∀ᵐ k ∂dk, ∃ z, p (i k) = p (lift a b j z))
    (hn : (∫⁻ z, (δ (lift a b j z) : ℝ≥0∞) ∂ν.prod μ) = dk Set.univ) :
    dk.map (p ∘ i) = ((ν.prod μ).withDensity
      fun z ↦ (δ (lift a b j z) : ℝ≥0∞)).map (p ∘ lift a b j) := by
  have : μ.IsMulRightInvariant := right_invariant
  obtain ⟨w,A,C,e⟩ := transported R D ha hb hj h ν μ hf
  have H : (∫⁻ z, (w ((p ∘ lift a b j) z) : ℝ≥0∞) ∂ν.prod μ) = dk Set.univ := by
    simpa only [Function.comp_apply,e] using hn
  simpa only [Function.comp_apply,e] using C.normalized
    (isOpen_univ.measure_pos dk Set.univ_nonempty).ne' H

variable [SecondCountableTopology X] [WeaklyLocallyCompactSpace G] [IsFiniteMeasureOnCompacts μ]
  [ν.IsOpenPosMeasure] [μ.IsOpenPosMeasure]

theorem orbit_normalization (ν : Measure X) (μ : Measure G)
    [ν.IsInvInvariant] [μ.IsInvInvariant] [ν.IsMulLeftInvariant] [μ.IsMulLeftInvariant]
    [IsFiniteMeasure ν] [SigmaFinite μ] [IsFiniteMeasureOnCompacts μ]
    [ν.IsOpenPosMeasure] [μ.IsOpenPosMeasure]
    (hf : ∀ᵐ k ∂dk, ∃ z, p (i k) = p (lift a b j z)) :
    ∃ c : ℝ≥0, 0 < c ∧
      dk.map (p ∘ i) = (((c • ν).prod μ).withDensity
        fun z ↦ (δ (lift a b j z) : ℝ≥0∞)).map (p ∘ lift a b j) := by
  have : μ.IsMulRightInvariant := right_invariant
  obtain ⟨w,A,C,e⟩ := transported R D ha hb hj h ν μ hf
  obtain ⟨S,hs,hp,ht⟩ := cell_patch (ν.prod μ) (R.projection.comp (lift_cont ha hb hj))
    (cell_preimage R D h)
  have hn := (isOpen_univ.measure_pos dk Set.univ_nonempty).ne'
  have hpos (z) : 0 < w ((p ∘ lift a b j) z) := by
    rw [Function.comp_apply,e]
    exact R.positive _
  obtain ⟨h₁,h₂⟩ := C.finite hn hpos hs hp ht
  obtain ⟨c,hc,hc'⟩ := C.rescale hn h₁ h₂
  exact ⟨c,hc,by simpa only [Measure.prod_smul_left,Function.comp_apply,e] using hc'⟩

end Compact
end BMSZ.Analysis.OpenCell
