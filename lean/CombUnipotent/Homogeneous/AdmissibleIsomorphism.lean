import CombUnipotent.Homogeneous.AdmissibleEntryLine
import CombUnipotent.Homogeneous.BundleIsomorphism

/-! # The isomorphism class of every admissible bundle on a nilpotent orbit -/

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

variable (E : ClassicalBundle O s)

include hb in
theorem admissible_fibre_line (hx : O.matrix E.base ∈ C.p) (ha : AdmissibleBundle E) :
    ∃ e : Cycle.Datum s (O.matrix E.base),
      E.fibre (classical_family O hs) = (orbitLine hs e).fibre (classical_family O hs) := by
  obtain ⟨e,he⟩ := admissible_entry_line hs hb _ hx ((admissible_fibre_iff hs E).mp ha)
  exact ⟨e,he.trans (orbitLine_fibre hs e).symm⟩

include hs hb in
theorem admissible_rank (hx : O.matrix E.base ∈ C.p) (ha : AdmissibleBundle E) : E.n = 1 := by
  obtain ⟨e,he⟩ := admissible_fibre_line hs hb E hx ha
  exact (congrArg Stabilizer.Entry.n he).trans (orbitLine_rank hs e)

include hb in
theorem admissible_isomorphic (hx : O.matrix E.base ∈ C.p) :
    AdmissibleBundle E ↔
      ∃ e : Cycle.Datum s (O.matrix E.base), E.Isomorphic (orbitLine hs e) := by
  constructor
  · intro ha
    obtain ⟨e,he⟩ := admissible_fibre_line hs hb E hx ha
    exact ⟨e,Bundle.isomorphic_of_fibre_eq _ he⟩
  rintro ⟨e,hi⟩
  obtain ⟨f,hf⟩ := hi.bijective
  exact (admissible_iso_iff hs f hf).mpr (orbitLine_admissible hs e)

include hb in
theorem admissible_class (hx : O.matrix E.base ∈ C.p) (ha : AdmissibleBundle E) :
    ∃ e : Cycle.Datum s (O.matrix E.base),
      fibreOrder (classical_family O hs) ((familyBundles s O).bundle E) = Stabilizer.atom e := by
  obtain ⟨e,he⟩ := admissible_fibre_line hs hb E hx ha
  refine ⟨e,?_⟩
  rw [bundle_class_eq _ _ _ he,orbitLine_class]

include hb in
theorem admissible_point (hx : O.matrix E.base ∈ C.p) (ha : AdmissibleBundle E) :
    ∃! e : Stabilizer.Data s O, pureBundle (familyBundles s O) E = linePoint hs e := by
  obtain ⟨e,he⟩ := admissible_fibre_line hs hb E hx ha
  have h : pureBundle (familyBundles s O) E = linePoint hs ⟨E.base,e⟩ :=
    congrArg (fun a ↦ TensorProduct.tmul ℤ (1 : ℂ) a) (bundle_class_eq _ _ _ he)
  exact ⟨⟨E.base,e⟩,h,fun d hd ↦ linePoint_injective hs (hd.symm.trans h)⟩

end BMSZ.Homogeneous
