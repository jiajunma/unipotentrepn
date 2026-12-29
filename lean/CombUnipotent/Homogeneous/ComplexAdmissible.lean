import CombUnipotent.Homogeneous.AdmissibleCone

/-! # The monoid of admissible classes after extension of scalars -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}

open ClassicalSpace.PolarOrbit.Infinitesimal Graded
variable {O : OrbitRanks V xs} {i : O.points}
  {b : Analysis.Kind}

variable [FiniteDimensional ℂ V] (hs : AC.ClassicalCover s) (hb : Realizes C b)

open scoped TensorProduct

include hs in
theorem orbitCone_effective : orbitCone s O ≤ (familyBundles s O).effective := by
  apply AddSubmonoid.closure_le.mpr
  rintro _ ⟨E,_,rfl⟩
  exact (familyBundles s O).nonneg.mp (algebraic_nonneg (classical_family O hs) E)

include hs in
theorem complexCone_actual : complexCone s O ≤ actualMonoid (familyBundles s O) := by
  intro z hz
  obtain ⟨a,ha,rfl⟩ := (complexCone_iff z).mp hz
  exact ⟨a,orbitCone_effective hs ha,rfl⟩

variable (hx : ∀ i : O.points, O.matrix i ∈ C.p)

include hb hx in
theorem complexCone_fibre (z : Classes (familyBundles s O)) :
    z ∈ complexCone s O ↔ ∃ a ∈ Stabilizer.admissibleCone s O,
      (1 : ℂ) ⊗ₜ[ℤ] a = fibreComplex (classical_family O hs) z := by
  rw [complexCone_iff]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨_,(orbitCone_iff hs hb hx a).mp ha,(fibreComplex_tmul _ _ _).symm⟩
  rintro ⟨a,ha,he⟩
  obtain ⟨x,rfl⟩ := (fibreOrder (classical_family O hs)).surjective a
  exact ⟨x,(orbitCone_iff hs hb hx _).mpr ha,
    (fibreComplex (classical_family O hs)).injective ((fibreComplex_tmul _ _ _).trans he)⟩

include hb hx in
theorem complexCone_lines :
    complexCone s O = AddSubmonoid.closure (Set.range (linePoint hs)) := by
  rw [complexCone,admissible_points hs hb hx]

include hs hb hx in
theorem admissible_nonzero (z : Classes (familyBundles s O)) (hz : z ∈ admissiblePoints s O) :
    z ≠ 0 ∧ z ∈ actual (familyBundles s O) := by
  refine ⟨?_,complexCone_actual hs (AddSubmonoid.subset_closure hz)⟩
  rw [admissible_points hs hb hx] at hz
  obtain ⟨e,rfl⟩ := hz
  exact linePoint_ne_zero hs e

end BMSZ.Homogeneous
