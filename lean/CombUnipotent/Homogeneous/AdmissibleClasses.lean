import CombUnipotent.Homogeneous.AdmissibleIsomorphism

/-! # The sets of integral and complex classes in JAMS (4.8) -/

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

def admissibleIntegral (s : Cover G C) (O : OrbitRanks V xs) :
    Set (familyBundles s O).K :=
  {x | ∃ E : ClassicalBundle O s, AdmissibleBundle E ∧ (familyBundles s O).bundle E = x}

def admissiblePoints (s : Cover G C) (O : OrbitRanks V xs) :
    Set (Classes (familyBundles s O)) :=
  {x | ∃ E : ClassicalBundle O s, AdmissibleBundle E ∧ pureBundle (familyBundles s O) E = x}

theorem orbitLine_mem (e : Cycle.Datum s (O.matrix i)) :
    (familyBundles s O).bundle (orbitLine hs e) ∈ admissibleIntegral s O :=
  ⟨_,orbitLine_admissible hs e,rfl⟩

theorem linePoint_mem (e : Stabilizer.Data s O) :
    linePoint hs e ∈ admissiblePoints s O :=
  ⟨_,orbitLine_admissible hs e.2,rfl⟩

omit [FiniteDimensional ℂ V] in
theorem admissiblePoints_eq : admissiblePoints s O =
    (fun a ↦ (1 : ℂ) ⊗ₜ[ℤ] a) '' admissibleIntegral s O := by
  ext x
  constructor
  · rintro ⟨E,hE,rfl⟩
    exact ⟨_,⟨E,hE,rfl⟩,rfl⟩
  rintro ⟨_,⟨E,hE,rfl⟩,rfl⟩
  exact ⟨E,hE,rfl⟩

variable (hx : ∀ i : O.points, O.matrix i ∈ C.p)

include hb hx in
theorem admissible_classes (x : (familyBundles s O).K) :
    x ∈ admissibleIntegral s O ↔
      ∃ (i : O.points) (e : Cycle.Datum s (O.matrix i)),
        fibreOrder (classical_family O hs) x = Stabilizer.atom e := by
  constructor
  · rintro ⟨E,hE,rfl⟩
    exact ⟨E.base,admissible_class hs hb E (hx _) hE⟩
  rintro ⟨i,e,he⟩
  have eq := (fibreOrder (classical_family O hs)).injective
    (he.trans (orbitLine_class hs e).symm)
  exact eq.symm ▸ orbitLine_mem hs e

include hb hx in
theorem admissible_points : admissiblePoints s O = Set.range (linePoint hs) := by
  ext x
  constructor
  · rintro ⟨E,hE,rfl⟩
    obtain ⟨e,he,-⟩ := admissible_point hs hb E (hx _) hE
    exact ⟨e,he.symm⟩
  rintro ⟨e,rfl⟩
  exact linePoint_mem hs e

include hb hx in
theorem admissible_points_complex (x : Classes (familyBundles s O)) :
    x ∈ admissiblePoints s O ↔
      ∃ (i : O.points) (e : Cycle.Datum s (O.matrix i)),
        fibreComplex (classical_family O hs) x = (1 : ℂ) ⊗ₜ[ℤ] Stabilizer.atom e := by
  rw [admissible_points hs hb hx]
  constructor
  · rintro ⟨⟨i,e⟩,rfl⟩
    exact ⟨i,e,orbitLine_complex hs e⟩
  rintro ⟨i,e,he⟩
  exact ⟨⟨i,e⟩,(fibreComplex (classical_family O hs)).injective
    ((orbitLine_complex hs e).trans he.symm)⟩

end BMSZ.Homogeneous
