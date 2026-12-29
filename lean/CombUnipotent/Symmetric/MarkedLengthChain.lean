import CombUnipotent.Analysis.NativeRallisLength
import CombUnipotent.Symmetric.MarkedSimpleMultiplicity

/-! # The chain condition for closed subrepresentations of a Fréchet action -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open BMSZ.Theory BMSZ.Theory.InducedUnitary
open BMSZ.Analysis BMSZ.Analysis.QuotientDual BMSZ.Analysis.SectionTen
open BMSZ.Analysis.SectionTen.Moment BMSZ.Analysis.SectionTen.InductionStep
open MeasureTheory

variable {G K : Type} [Group G] [Group K] [TopologicalSpace K]
  (i : K →* G) (X : Action G)
variable [SecondCountableTopology K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
  (dk : Measure K) [IsFiniteMeasure dk] [dk.IsOpenPosMeasure] [dk.IsMulRightInvariant]
  [PolynormableSpace ℂ X.V] [FirstCountableTopology X.V]
  (hv : @CompleteSpace X.V (IsTopologicalAddGroup.rightUniformSpace _))
  (hc : ∀ x, Continuous fun k ↦ X.act (i k)⁻¹ x)

include dk hv hc in
theorem le_of_compact_finite (M N : Invariant (operators X))
    (hm : ∀ x ∈ M.val, FiniteOrbit i (operators X) x → x ∈ N.val) : M ≤ N := by
  let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  have ht (x) : Continuous fun k ↦ operators X (i k)⁻¹ x := hc x
  have ha := accepts_compact (dk := dk) (i := fun k ↦ (i k)⁻¹) ht
  exact closed_span ht (OpenCell.Kernels.separates_compact K) ha M N hm

variable {V I : Type} [AddCommGroup V] [Module ℂ V] {P : Moment.Paths V G I}
  {D : Moment.Differential P (operators X)}
  (h : HarishChandra.FiniteLength (π := operators X) i D)

include dk hv hc h in
/-- The functor of taking compact finite vectors strictly preserves inclusions
of closed subrepresentations, with the same paths as in the length hypothesis. -/
theorem strict_part : StrictMono h.part := by
  intro M N hmn
  refine lt_of_le_not_ge (show M.val ⊓ _ ≤ N.val ⊓ _ from inf_le_inf_right _ hmn.le) ?_
  intro he
  apply hmn.not_ge
  apply le_of_compact_finite i X dk hv hc N M
  intro x hx hf
  exact (show x ∈ (h.part M).val from he (show x ∈ (h.part N).val from ⟨hx, hf⟩)).1

include dk hv hc h in
theorem acc_of_length : ACC (operators X) :=
  (InvImage.wf h.part h.acc).mono (fun _ _ hlt ↦ strict_part i X dk hv hc h hlt)

variable [Finite I]

include hv h in
theorem multiplicity_of_length : IrreducibleMultiplicity i (operators X) :=
  h.countable.irreducible hv

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep
