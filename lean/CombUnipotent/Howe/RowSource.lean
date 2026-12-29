import CombUnipotent.Howe.AdmissibleSource
import CombUnipotent.Analysis.IntegralCycleFamilyMake
import CombUnipotent.Analysis.IntegralCycleFamilyLowerFirst
import CombUnipotent.Analysis.OpenCellCompactFiber

/-!
# Open joint duality on the first oscillator of a doubled family

Use the compact filtration of the preceding row with its actual Haar
measure. A unitary character twist preserves compact admissibility.
Only the first oscillator of the family enters the assertion.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open BMSZ.Orbit BMSZ.Orbit.MYD _root_.ILS
open InductionStep InductionStep.ClassicalGroup QuotientDual Symplectic
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open

variable {A S U R : ClassicalGroup} {s : Kind} {xs ys : DualPart} {q : Signs}
  {a : A.CoverData} {v : MarkedCycle}
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [PolynormableSpace ℂ E] [FirstCountableTopology E]
  {π : A.G →* (E →L[ℂ] E)}

theorem compact_twist (χ : UnitaryCharacter A.G) (ha : (assignment a ys).has π v)
    (hc : @CompleteSpace E (IsTopologicalAddGroup.rightUniformSpace _)) :
    CompactSource A (χ.twist π) := by
  obtain ⟨_,hu,_,g,_⟩ := ha
  have := hu.separated
  have hm := InductionStep.admissible (dk := A.dk) (i := A.native.K.subtype) (t := π)
    hc hu.strong (g.countableTypes.irreducible hc)
  have ht : Continuous (fun k : A.native.K ↦ χ.val (k.val)⁻¹) :=
    χ.cont.comp continuous_subtypeVal.inv
  refine ⟨inferInstance,inferInstance,hu.separated,hc,fun x ↦ ht.smul (hu.strong x),?_⟩
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  exact OpenCell.Compact.twist (χ := χ.val) (i₁ := A.native.K.subtype) hm ht

omit [PolynormableSpace ℂ E] [FirstCountableTopology E] in
theorem first_joint (F : ClassicalGroup.Family A U R s xs q) (k : Cases s xs)
    (e : F.S k = S) (h : CompactSource A π)
    [Nontrivial E] (hi : Positive.Irreducible (fun g ↦ (π g).toLinearMap)) :
    JointHowe (place F k e).Ω π := by
  subst S
  let m := F.phase k
  let P : SchrödingerPair (F.S k) A :=
    ⟨m.middle,m.source,(F.d k).src,_,(F.d k).first,(F.d k).D,
      m.first.normalized m.middle.standard m.source.standard (.inl (F.d k).src)⟩
  exact P.admissible_joint h hi

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
