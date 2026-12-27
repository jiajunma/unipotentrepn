import CombUnipotent.Analysis.IntegralTenAnnihilator

/-! # The BK annihilator test on the full smooth lift and its subquotients -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

variable {G : Type*} [Group G] {X : Type*} [AddCommGroup X] [Module ℂ X]
  [TopologicalSpace X] {t : G →* (X →L[ℂ] X)} {B : Form X}
variable {R : Type*} [Ring R] [Algebra ℂ R] {d : R →ₐ[ℂ] Module.End ℂ X}
variable {K : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  {dk : Measure K} {i : K →* G}
variable [IsTopologicalGroup K] [BorelSpace K] [CompactSpace K] [IsFiniteMeasure dk]
  [dk.IsMulRightInvariant] [dk.IsOpenPosMeasure]
variable [SecondCountableTopology K]
variable [IsTopologicalAddGroup X] [PolynormableSpace ℂ X]
  [FirstCountableTopology X] [T2Space X]
  (hc : @CompleteSpace X (IsTopologicalAddGroup.rightUniformSpace _))
  (hs : ∀ x, Continuous fun k ↦ t (i k)⁻¹ x)
  (hsep : (OpenCell.Kernels.algebra (K := K)).SeparatesPoints)

include dk hc hs hsep in
theorem Derived.smooth (h : Derived t d) : algebraicAnn i t d = annihilator d := by
  let : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
  have := OpenCell.frechet_baire X
  have := separating (X := X)
  exact h.annihilator_eq hs (accepts_compact (dk := dk) (i := fun k ↦ (i k)⁻¹) hs) hsep

variable (M S : Invariant t)

omit [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] [FirstCountableTopology X]
  [T2Space X] in
theorem over_closed : IsClosed (over M S : Set M.val) :=
  S.prop.1.preimage continuous_subtypeVal

include hs in
omit [PolynormableSpace ℂ X] [FirstCountableTopology X] [T2Space X]
  [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K] [SecondCountableTopology K] in
theorem layer_strong (x : Layer M S) : Continuous fun k ↦ onLayer M S (i k)⁻¹ x := by
  obtain ⟨y,rfl⟩ := (over M S).mkQ_surjective x
  exact (over M S).continuous_mkQ.comp ((hs y.val).subtype_mk (fun k ↦ M.prop.2 _ _ y.prop))

include dk hc hs hsep in
omit [T2Space X] in
theorem Derived.layer (h : Derived t d) (h' : Stable t d) :
    algebraicAnn i (onLayer M S) (action h' M S) = annihilator (action h' M S) := by
  let : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace M.val := M.prop.1.isComplete.completeSpace_coe
  have : FirstCountableTopology M.val :=
    TopologicalSpace.firstCountableTopology_induced _ X Subtype.val
  have : IsUniformAddGroup M.val := .comap M.val.toAddSubgroup.subtype
  have := over_closed M S
  have := polynormable_quotient (over M S)
  have := first_quotient (over M S)
  exact (h.subquotient h' M S).smooth (dk := dk)
    (QuotientAddGroup.completeSpace_right M.val (over M S).toAddSubgroup)
    (layer_strong hs M S) hsep

end InductionStep

end BMSZ.Analysis.SectionTen
