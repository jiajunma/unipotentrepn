import CombUnipotent.Theory.InductionFrame
import CombUnipotent.Analysis.IntegralCycleGradedLaw
import CombUnipotent.Analysis.IntegralCycleFamilyAdjoint
import CombUnipotent.Analysis.IntegralCycleFamilyParabolicSupport
import CombUnipotent.Orbit.HalfRank

/-! # Associated cycles of the mixed-parity induction with arbitrary multiplicities -/

noncomputable section
namespace BMSZ.Theory

open Orbit Counting Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle
open Stabilizer Stabilizer.FamilyBounds
open ClassicalSpace.PolarOrbit OrbitFibre OrbitFibre.Polarized
open Analysis.QuotientDual PolynomialImage

variable {S : Stage}

/-- The rank inequalities of the normalized column list hold on the
entire Zariski closure of the prescribed real branch. -/
theorem OrbitFrame.below (u : OrbitFrame S) {T : Module.End ℂ S.V}
    (h : T ∈ expectedVariety S.space S.rows S.sig.kind) : Below T u.orbit := by
  refine FamilyBounds.Weak.below_closure ?_ h
  rintro Y ⟨_,hc,_⟩ i
  have hy : HasColumns Y u.orbit :=
    HalfFlag.of_height hc.nilpotent fun j ↦ (u.orbit_column j).trans (hc.height j)
  exact (hy i).le

attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open

/-- Both determinant characters act on the unrestricted assignment.
The graded twist formula applies to every power layer. -/
theorem OrbitFrame.characters (u : OrbitFrame S) (d : S.toClassicalGroup.CoverData)
    (e : S.cycles = assignment d u.orbit) : CharacterLaw S := by
  let J := index S.toClassicalGroup u.orbit
  refine PolynomialImage.characters (P := u.P)
    (Z := (J.reduced (shared_normal _)).associated (shared_covers d)) e
    (PolynomialImage.doubles S u.finite) fun ho ↦ ?_
  exact ⟨J.gradedLaw (shared_normal _) (shared_covers d) (fun _ ↦ rfl) ho 1 1,
    J.gradedLaw (shared_normal _) (shared_covers d) (fun _ ↦ rfl) ho 0 1⟩

/-- Forgetting the marks still gives the weak cycle on every good
filtration, with no multiplicity restriction. -/
theorem OrbitFrame.reading_of_assignment (u : OrbitFrame S) (d : S.toClassicalGroup.CoverData)
    (e : S.cycles = assignment d u.orbit) : u.Reads := by
  intro X _ _ _ t v h F f
  rw [e] at h
  have := h.2.1.group
  have := h.2.1.poly
  have := h.2.1.separated
  have := Moment.separating (X := X)
  exact PolynomialImage.weak_read f (FamilyBounds.Weak.real_shared d)
    (S.native.paths_linear d.finite) (FamilyBounds.Weak.adjoint d h.1)
    ((index S.toClassicalGroup u.orbit).forgets (shared_normal _)) h.2

/-- The unrestricted geometric assignment is defined on the whole
induced representation before its irreducibility is known. -/
theorem InductionFrame.cycleDomain (r : InductionFrame S) (d : S.toClassicalGroup.CoverData)
    (e : S.cycles = assignment d r.tests.orbit)
    (hc : @CompleteSpace r.X.E (IsTopologicalAddGroup.rightUniformSpace _))
    (hg : Genuine S.native.defining r.X.π) : r.CycleDomain := by
  intro F f hv
  let : UniformSpace r.X.E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup r.X.E := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace r.X.E := hc
  have ha := FamilyBounds.Weak.compact_admits (A := S.toClassicalGroup) r.X.strong
  have hn := FamilyBounds.Weak.rank_support (d := d) f
    (fun _ h ↦ r.tests.below (hv h))
  have := Polarized.graded_noetherian f
  have hr : (FamilyBounds.Weak.reader d r.tests.orbit).valid f.compact := by
    exact Cycle.valid_iff.mpr ⟨inferInstance,FamilyBounds.Weak.nilpotent_of_support hn,
      graded_extension f (FamilyBounds.Weak.real_shared d) ha (S.native.paths_linear d.finite)
        (FamilyBounds.Weak.adjoint d r.X.strong) (FamilyBounds.Weak.factors d hg)⟩
  rw [e]
  exact ⟨_,r.X.strong,ha,F,f,hr,rfl⟩

end BMSZ.Theory
