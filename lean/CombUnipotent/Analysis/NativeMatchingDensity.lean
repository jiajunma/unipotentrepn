import CombUnipotent.Analysis.NativeMatchingSpace

/-! # Compact vectors are represented by both smooth duals -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open MeasureTheory QuotientDual BMSZ.Analysis.Positive
open SectionTen.Moment.Cycle.Stabilizer.FamilyBounds Bar

attribute [local instance] dk_compact dk_count dk_finite dk_open dk_inv dk_right

variable {A : ClassicalGroup} {d : A.CoverData}
  {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (V →L[ℂ] V)} {J : Pairing E V} {F : Form E}

theorem SmoothModerate.compact_forward (a : SmoothModerate A π) :
    Accepts A.dk A.native.K.subtype π {κ | Continuous κ} := by
  have := a.poly
  have := a.count
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have := a.complete
  exact accepts_compact (fun x ↦ (a.strong x).comp continuous_subtypeVal)

variable (b : Contragredient d π σ J) (U : UnitaryForm (fun g ↦ π g) F)
include b U

theorem Contragredient.first_dense : DenseRange (Matching.first F J) := by
  have a := b.left.unitary_dual U
  apply b.left.toSmoothModerate.compact_dense.mono
  intro x hx
  have hx' : FiniteOrbit A.native.K.subtype π x := hx
  have := a.right.poly
  obtain ⟨v,hv⟩ := b.pairing.match_seed a.pairing b.left.admissible
    b.right.toSmoothModerate.compact_forward (toBar x)
    (finite_reproduced A.dk A.native.K.subtype (conjugateAction π) (toBar x)
      ((a.right.strong _).comp continuous_subtypeVal) hx'.conjugate)
  exact ⟨⟨(x,toBar v), fun y ↦ (hv y).symm⟩,rfl⟩

theorem Contragredient.second_dense : DenseRange (Matching.second F J) := by
  have a := b.left.unitary_dual U
  apply b.right.toSmoothModerate.compact_dense.mono
  intro v hv
  have := b.right.poly
  obtain ⟨x,hx⟩ := a.pairing.match_seed b.pairing b.left.admissible
    a.right.toSmoothModerate.compact_forward v
    (finite_reproduced A.dk A.native.K.subtype σ v
      ((b.right.strong _).comp continuous_subtypeVal) hv)
  exact ⟨⟨(ofBar x,toBar v), hx⟩,rfl⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
