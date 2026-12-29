import CombUnipotent.Homogeneous.MarkingClass

/-! # The exact image of markings on each orbit -/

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

open BMSZ.Orbit.MYD _root_.ILS
open scoped TensorProduct

variable {η : G →* ℂ} (J : Indexed s O) (hc : Correction s η)

/-- All allowed markings on the stated representative. -/
def markings (C : ClassicalSpace V) (x : Module.End ℂ V) (b : Analysis.Kind) :
    Set MarkedPoint :=
  {p | ∃ E : ILS, Fits C x E ∧ MYD.Typed b E ∧ E.marked = p}

theorem label_mem (z : admissiblePoints s O) :
    label hs hb J hc z ∈ markings C (O.matrix (baseOrbit hs hb J z)) b := by
  obtain ⟨⟨i,e⟩,rfl⟩ := (datumEquiv hs J.slice hb).surjective z
  rw [label_datum,baseOrbit_datum]
  obtain ⟨E,_,hf,ht,he⟩ := Cycle.Datum.spec hb (J.slice i)
    (O.column i i.prop).nilpotent hc e
  exact ⟨E,hf,ht,he⟩

theorem baseOrbit_nonempty (i : O.points) :
    Set.Nonempty {z | baseOrbit hs hb J z = i} ↔ Nonempty (Cycle.Datum s (O.matrix i)) := by
  constructor
  · rintro ⟨z,hz⟩
    change baseOrbit hs hb J z = i at hz
    subst i
    exact ⟨((datumEquiv hs J.slice hb).symm z).2⟩
  rintro ⟨e⟩
  exact ⟨_,baseOrbit_datum hs hb J ⟨i,e⟩⟩

/-- The nonemptiness clause in (9.16) is imposed on the geometric domain. -/
theorem label_bijective (i : O.points) (hne : Set.Nonempty {z | baseOrbit hs hb J z = i}) :
    Set.BijOn (label hs hb J hc) {z | baseOrbit hs hb J z = i}
      (markings C (O.matrix i) b) := by
  refine ⟨?_,(label_injective hs hb J hc).injOn,?_⟩
  · intro z hz
    change baseOrbit hs hb J z = i at hz
    rw [← hz]
    exact label_mem hs hb J hc z
  intro p hp
  obtain ⟨e,_,he⟩ := (Cycle.Datum.bijective hb (J.slice i) (O.column i i.prop).nilpotent
    hc ((baseOrbit_nonempty hs hb J i).mp hne)).surjOn hp
  exact ⟨_,baseOrbit_datum hs hb J ⟨i,e⟩,(label_datum hs hb J hc ⟨i,e⟩).trans he⟩

theorem label_range (p : MarkedPoint) :
    p ∈ Set.range (label hs hb J hc) ↔
      ∃ i : O.points, Nonempty (Cycle.Datum s (O.matrix i)) ∧
        p ∈ markings C (O.matrix i) b := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨_,(baseOrbit_nonempty hs hb J _).mp ⟨z,rfl⟩,label_mem hs hb J hc z⟩
  rintro ⟨i,h,hp⟩
  obtain ⟨z,_,hz⟩ := (label_bijective hs hb J hc i
    ((baseOrbit_nonempty hs hb J i).mpr h)).surjOn hp
  exact ⟨z,hz⟩

end BMSZ.Homogeneous
