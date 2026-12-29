import CombUnipotent.Theory.JAMSCompactOrbit
import CombUnipotent.Theory.JAMSCompactOrbitProofs
import CombUnipotent.Theory.JAMSCompactOrbitIdentities
import CombUnipotent.Theory.JAMSWeakFlow
import CombUnipotent.Theory.InducedUnitaryHilbert
import CombUnipotent.Analysis.IntegralGradedAverages
import CombUnipotent.Analysis.IntegralTenAnnihilator
import CombUnipotent.Analysis.QuotientDualModerate
import CombUnipotent.Analysis.PositivePeterSeparation

/-! # A common finite piece for all compact infinitesimal directions -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Analysis InducedUnitary MeasureTheory MeasureTheory.Measure RankTwo Minimal

variable {G K : Type} [Group G] [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  (X : Action G) (i : K →* G)
  [PolynormableSpace ℂ X.V] [FirstCountableTopology X.V]

/-- One nonzero finite vector suffices. Apply the scalar detection theorem
at the identity with the normalized Haar measure on the given group. -/
theorem compact_finite_vector (hn : Nontrivial X.V)
    (hc : @CompleteSpace X.V (IsTopologicalAddGroup.rightUniformSpace _))
    (ho : ∀ v, Continuous fun k ↦ X.act (i k) v) :
    ∃ v, v ≠ 0 ∧ QuotientDual.FiniteOrbit i (operators X) v := by
  let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  let : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  let : CompleteSpace X.V := hc
  have : SeparatingDual ℂ X.V := SectionTen.Moment.separating
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let dk : Measure K := haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  have : IsProbabilityMeasure dk := ⟨haarMeasure_self⟩
  have : dk.IsMulRightInvariant :=
    ⟨fun y ↦ isHaarMeasure_eq_of_isProbabilityMeasure (dk.map (· * y)) dk⟩
  have hs (v : X.V) : Continuous fun k ↦ operators X (i k)⁻¹ v := by
    simp only [← map_inv]
    exact (ho v).comp continuous_inv
  have ha := QuotientDual.accepts_compact (dk := dk)
    (i := fun k ↦ (i k)⁻¹) (σ := operators X) hs
  exact finite_from_detection _ (SectionTen.InductionStep.finite_detects
    (t := operators X) (i := i) hs ha (OpenCell.Kernels.separates_compact K))

/-- Closedness of a finite-dimensional subspace allows differentiation
against all continuous linear functionals vanishing on it. -/
theorem finite_weak_stable {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V] [PolynormableSpace ℂ V]
    (S : Submodule ℂ V) [FiniteDimensional ℂ S]
    {u : ℝ → V →L[ℂ] V} {A : Module.End ℂ V}
    (hu : WeakFlow u A) (h : ∀ t, ∀ x ∈ S, u t x ∈ S) :
    ∀ x ∈ S, A x ∈ S := by
  let : Module ℝ V := Module.compHom V (algebraMap ℝ ℂ)
  let : IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V
  let : LocallyConvexSpace ℝ V := (PolynormableSpace.withSeminorms ℂ V).toLocallyConvexSpace
  intro x hx
  by_contra hn
  obtain ⟨L, r, hb, hr⟩ := separate_finite_piece S _ hn
  have hz := zero_from_real_bound S L r hb
  have h0 := vanishing_derivative (hu.2.2 x L) (fun t ↦ hz _ (h t x hx))
  rw [h0] at hr
  have h' := hb _ S.zero_mem
  rw [map_zero] at h'
  exact lt_asymm h' hr

/-- The piece may be chosen before specifying any of the compact
generators. Continuity is required only on the compact orbits. -/
theorem finite_compact_piece (hn : Nontrivial X.V)
    (hc : @CompleteSpace X.V (IsTopologicalAddGroup.rightUniformSpace _))
    (ho : ∀ v, Continuous fun k ↦ X.act (i k) v) :
    ∃ S : Submodule ℂ X.V, Nontrivial S ∧ FiniteDimensional ℂ S ∧
      (∀ k, ∀ x ∈ S, operators X (i k) x ∈ S) ∧
      ∀ (u : ℝ → X.V →L[ℂ] X.V) (A : Module.End ℂ X.V), WeakFlow u A →
        (∀ t, ∃ k, u t = operators X (i k)) → ∀ x ∈ S, A x ∈ S := by
  obtain ⟨v, hv, hf⟩ := compact_finite_vector X i hn hc ho
  let σ := (operators X).comp i
  let S := Submodule.span ℂ (Set.range fun k ↦ σ k v)
  have : FiniteDimensional ℂ S := hf
  have hm : v ∈ S := orbit_in_span σ v (by rw [map_one]; rfl)
  have hs : ∀ k, ∀ x ∈ S, σ k x ∈ S :=
    span_stable σ v (fun k l ↦ by rw [map_mul]; rfl)
  refine ⟨S, piece_nontrivial S v hv hm, hf, hs, ?_⟩
  intro u A hu hk
  apply finite_weak_stable S hu
  intro t
  obtain ⟨k, he⟩ := hk t
  rw [he]
  exact hs k

end BMSZ.Theory.Paper.JAMS
