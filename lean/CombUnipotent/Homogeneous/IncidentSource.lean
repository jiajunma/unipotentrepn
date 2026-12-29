import CombUnipotent.Homogeneous.QuotientBound
import CombUnipotent.Homogeneous.ReadAtQuotient
import CombUnipotent.Homogeneous.DataCover

/-! # The unique source orbit over a target orbit of a regular descent -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {s : Cover G C} {t : Cover H P}
  {xs ys : DualPart} {b : Analysis.Kind}
  {i : (orbitRanks C ys).points} {j : (orbitRanks P xs).points}
  {f : W →ₗ[ℂ] V}
  {A : AC.Generator s ys} {B : AC.Generator (dualCover t) xs}
  {v : AC.KGroup (dualCover t) xs}
  {L : AC.KGroup s ys →+ AC.KGroup (dualCover t) xs}

open Stabilizer

variable (hd : P.IsHoweDual C) (hr : DualPart.RegularDescent xs (finrank ℂ V))
  (hb : Realizes P b)
  {a a' : (source C xs).points}

include hd hr hb

theorem incident_source_label (hi : (AC.incident P C a j).Nonempty) :
    let J := (orbitRanks_placed P xs).index (dataCover P b)
    ∃ R, SYD.descend? (J.base j).unmark C.gradingSignature = some R ∧ SYD.point R = a.val := by
  intro J
  let I := (orbitRanks_placed C (DualPart.momentDescent xs (finrank ℂ V))).index
    (dataCover C b.dual)
  obtain ⟨R,hR,he⟩ :=
    (geom_incident_iff hd hr hb (J.fits j) (I.fits a)).mp hi
  rw [← signature_eq (I.slice a) ((source C xs).column a a.prop).nilpotent (I.fits a)] at hR
  exact ⟨R,hR,he.trans (I.signed a)⟩

theorem unique_source_orbit (hi : (AC.incident P C a j).Nonempty)
    (hi' : (AC.incident P C a' j).Nonempty) : a = a' := by
  obtain ⟨R,hR,he⟩ := incident_source_label hd hr hb hi
  obtain ⟨S,hS,he'⟩ := incident_source_label hd hr hb hi'
  obtain rfl := Option.some.inj (hR.symm.trans hS)
  exact Subtype.ext (he.symm.trans he')

end BMSZ.Homogeneous
