import CombUnipotent.Analysis.StarGenerationCriterion

/-! # A scalar criterion on irreducible quotients suffices for the strict sequence -/

noncomputable section
namespace BMSZ.Analysis.StarExact
open SectionTen SectionTen.InductionStep SectionTen.Moment MeasureTheory Topology QuotientDual
open scoped Classical

variable {G K X Y : Type*} [Group G] [Group K]
  [AddCommGroup X] [Module ℂ X] [UniformSpace X] [IsUniformAddGroup X]
  [PolynormableSpace ℂ X] [FirstCountableTopology X] [CompleteSpace X] [T2Space X]
  {t : G →* X →L[ℂ] X}
  [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] [SecondCountableTopology G]
  {dg : Measure G} [SigmaFinite dg] {w : G → ℝ}
  {i : K →* G} (W : Decay.Weight dg w)

/-- Only a scalar lower bound on one compact finite orbit in each
irreducible subquotient. -/
def SimpleLower (W : Decay.Weight dg w) (i : K →* G) (t : G →* X →L[ℂ] X) :=
  ∀ M S : Invariant t, S < M →
    Positive.Irreducible (fun g ↦ (onLayer M S g).toLinearMap) →
    ∃ v, FiniteOrbit i (onLayer M S) v ∧ W.Lower (fun g ↦ onLayer M S g v)

omit [T2Space X] in
theorem SimpleLower.generated (hc : ∀ x, Continuous fun g ↦ t g x)
    (hm : Moderate w t) (h : SimpleLower W i t) : SimpleGeneration dg w i t := by
  intro M S hS hs
  obtain ⟨v,hv,ha⟩ := h M S hS hs
  have : CompleteSpace M.val := M.prop.1.isComplete.completeSpace_coe
  have : FirstCountableTopology M.val :=
    TopologicalSpace.firstCountableTopology_induced _ X Subtype.val
  have : IsUniformAddGroup M.val := .comap M.val.toAddSubgroup.subtype
  have := polynormable_quotient (over M S)
  have := first_quotient (over M S)
  let : UniformSpace (Layer M S) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (Layer M S) := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace (Layer M S) :=
    QuotientAddGroup.completeSpace_right M.val (over M S).toAddSubgroup
  refine W.generated (t := onLayer M S) ?_ ?_ ha hv
  · intro x
    obtain ⟨y,rfl⟩ := (over M S).mkQ_surjective x
    exact (over M S).continuous_mkQ.comp
      ((hc y.val).subtype_mk fun g ↦ M.prop.2 _ _ y.prop)
  intro x p hp
  obtain ⟨y,rfl⟩ := (over M S).mkQ_surjective x
  exact hm.restricted M.prop.2 y (p.comp (over M S).mkQ)
    (hp.comp (over M S).continuous_mkQ)

variable [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [IsTopologicalGroup K]
  [SecondCountableTopology K] [CompactSpace K] {dk : Measure K} [IsFiniteMeasure dk]
  [dk.IsMulRightInvariant] [dk.IsOpenPosMeasure] [dk.IsInvInvariant] [T2Space K]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [PolynormableSpace ℂ Y] [T2Space Y]
  {r : G →* Y →L[ℂ] Y} {M : Pairing X Y}
  {V J : Type*} [AddCommGroup V] [Module ℂ V] [Fintype J]
  {P : Paths V G J} {F : Layers V X} {B : Layers V Y}

theorem CompactSource.generated (c : CompactSource dk i t r M)
    (hc : ∀ x, Continuous fun g ↦ t g x) (hm : Moderate w t)
    (hf : Layers.Good P i t F) (hb : Layers.Good P i r B)
    (h : SimpleLower W i t) (S : Submodule ℂ X) (hs : IsClosed (S : Set X))
    (hS : ∀ g x, x ∈ S → t g x ∈ S) :
    SchwartzGenerated dg w i (restricted t S hS) :=
  c.subrepresentations hc hm hf hb (h.generated W hc hm) S hs hS

variable {Z : Type*} [AddCommGroup Z] [Module ℂ Z] [UniformSpace Z] [IsUniformAddGroup Z]
  [PolynormableSpace ℂ Z] [FirstCountableTopology Z] [CompleteSpace Z] {s : G → Z →L[ℂ] Z}

theorem CompactSource.closed (c : CompactSource dk i t r M)
    (hc : ∀ x, Continuous fun g ↦ t g x) (hm : Moderate w t)
    (hf : Layers.Good P i t F) (hb : Layers.Good P i r B) (h : SimpleLower W i t)
    (hi : Continuous i) (hs : ∀ z, Continuous fun g ↦ s g z) (hms : Moderate w s) :
    ClosedImages s t :=
  closed_images_of_moderate hi c hs hms (c.generated W hc hm hf hb h)

end BMSZ.Analysis.StarExact
