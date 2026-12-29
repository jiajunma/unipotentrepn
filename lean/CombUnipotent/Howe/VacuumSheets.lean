import CombUnipotent.Howe.VacuumPaths
import CombUnipotent.Analysis.IntegralCycleReflectionOrigin
import CombUnipotent.Homogeneous.PairVacua

/-!
# Real points of the two compact covers

A lift of each compact matrix does not by itself determine both sheets.
For the metaplectic factor we use the given compact pullback isomorphism.
-/

noncomputable section
namespace BMSZ.AC
open Module Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open Analysis.Symplectic Analysis.Heisenberg Fock.Schrodinger
open ClassicalSpace ClassicalSpace.PolarOrbit
open Cycle.Stabilizer Cycle.Stabilizer.SquareRoot

variable {S A : ClassicalGroup}

theorem lift_onto (d : S.CoverData) (e : ℤ)
    (g : (cover S.space S.sig.kind e).realCompact) :
    ∃ k : S.native.K, ClassicalLift.compactLift d.standard.line k = g.val := by
  obtain ⟨y,hy⟩ := FamilyBounds.covers d.standard.line e _ g.prop
  have hp : FamilyBounds.matrix S y = projection S.space S.sig.kind g.val := Subtype.ext hy
  by_cases hm : S.sig.kind = .M
  · let m := d.standard.mp hm
    have he : (g.val.val.2.val)^2 = LinearMap.det
        (OrthogonalSum.positive S.space (S.native.defining.data.rep y)) := by
      change (root _ _ g.val)^2 = Two.gradeDet S.native.defining y
      rw [square _ _ hm,FamilyBounds.delta_eq,hp]
    let u : Two.CompactLine.cover S.space :=
      ⟨(S.native.defining.data.rep y,g.val.val.2),y.prop,he⟩
    obtain ⟨k,hk⟩ := m.equiv.surjective u
    have hm' : S.native.defining.data.rep k = S.native.defining.data.rep y :=
      (m.over k).symm.trans (congrArg (fun z ↦ z.val.1) hk)
    refine ⟨k,SquareRoot.ext _ _ ?_ ?_⟩
    · exact (show FamilyBounds.matrix S k = FamilyBounds.matrix S y from
        Subtype.ext (congrArg (fun z : S.space.realGroup ↦ z.val) hm')).trans hp
    change (if S.sig.kind = .M then d.standard.line.value k else 1) = _
    rw [ite_eq_left hm,Two.Standard.line,Two.CompactLine.canonical,dite_eq_left hm]
    change m.root k = _
    rw [m.root_apply k k.prop]
    exact congrArg (fun z ↦ z.val.2.val) hk
  exact ⟨y,(linear _ _ hm).injective hp⟩

theorem actual_sheets (hd : A.sig.kind = S.sig.kind.dual) (h : S.space.IsHoweDual A.space) :
    ClassicalCover (ClassicalLift.source S A) ∧ ClassicalCover (ClassicalLift.target S A) := by
  have hb : Graded.Realizes S.space S.sig.kind := by
    rw [Graded.Realizes,S.native.matched.d,S.native.matched.eps,
      Analysis.Polar.Lie.sign,Analysis.Polar.Lie.grading,Analysis.Polar.Lie.diagonal]
    cases S.sig.kind <;> exact ⟨rfl,rfl⟩
  have hz (T : ClassicalGroup) :
      Analysis.RootDensity.Valid T.sig.kind T.space.gradingSignature.1 T.space.gradingSignature.2 := by
    rw [T.native.matched.signature]
    exact T.sig.valid
  have he (T : ClassicalGroup) :
      Two.imbalance T.sig = (T.space.gradingSignature.1 : ℤ) - T.space.gradingSignature.2 := by
    rw [T.native.matched.signature]
    rfl
  have hw := hz A
  rw [hd] at hw
  constructor
  · unfold ClassicalLift.source FamilyBounds.src
    rw [hd,he]
    exact Homogeneous.source_classical h hb hw (hz S)
  unfold ClassicalLift.target FamilyBounds.tgt
  rw [he]
  exact Homogeneous.target_classical h hb hw (hz S)

end BMSZ.AC
