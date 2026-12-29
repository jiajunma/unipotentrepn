import CombUnipotent.Symmetric.MarkedLengthDescent

/-! # Finite length and the scalar comparison for commutative Cartans -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open BMSZ.Theory BMSZ.Theory.InducedUnitary
open BMSZ.Analysis BMSZ.Analysis.QuotientDual BMSZ.Analysis.SectionTen
open BMSZ.Analysis.SectionTen.Moment BMSZ.Analysis.SectionTen.InductionStep
open MeasureTheory

variable {G K : Type} [Group G] [Group K] [TopologicalSpace K]
  (i : K →* G) (X : Action G)
variable [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
  (dk : Measure K) [IsFiniteMeasure dk] [dk.IsOpenPosMeasure] [dk.IsMulRightInvariant]
  [PolynormableSpace ℂ X.V] [FirstCountableTopology X.V]
  (hv : @CompleteSpace X.V (IsTopologicalAddGroup.rightUniformSpace _))
  (hc : ∀ x, Continuous fun k ↦ X.act (i k)⁻¹ x)
variable {V I : Type} [AddCommGroup V] [Module ℂ V] {P : Moment.Paths V G I}
  {D : Moment.Differential P (operators X)}
  (h : HarishChandra.FiniteLength (π := operators X) i D)
variable [SecondCountableTopology K] [Finite I]

include dk hv hc h in
theorem finite_of_length (hz : ∀ g k, Commute g (i k)) : FiniteDimensional ℂ X.V :=
  finite_of_acc i X dk hv hc hz
    (rank_of_multiplicity i X dk hv hc (multiplicity_of_length i X hv h))
    (acc_of_length i X dk hv hc h)

variable [TopologicalSpace G] [IsMulCommutative G] [ContinuousInv G]
  (hi : Continuous i) (hs : ∀ x, Continuous fun g ↦ X.act g x)

include dk hv h hi hs

/-- The finite length hypothesis is on the compact finite vectors only.
It imposes no simplicity or finite multiplicity assumption on the action. -/
theorem finite_cartan_of_length : FiniteDimensional ℂ X.V :=
  finite_of_length i X dk hv (fun x ↦ (hs x).comp hi.inv) h (fun g k ↦ mul_comm' g (i k))

theorem character_of_length (hx : X.Simple) :
    Module.finrank ℂ X.V = 1 ∧
      ∃! χ : G →* ℂ, Continuous χ ∧ ∀ g v, X.act g v = χ g • v := by
  have hm := multiplicity_of_length i X hv h
  exact ⟨dimension_of_multiplicity i X dk hi hv hs hm hx,
    continuous_character i X dk hi hv hs hm hx⟩

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep
