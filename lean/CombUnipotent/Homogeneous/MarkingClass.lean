import CombUnipotent.Homogeneous.ClassicalAdmissible
import CombUnipotent.Analysis.IntegralCycleReflectionRecover

/-! # The marking map of (9.16) on the actual classes of (4.8) -/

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

/-- The orbit of a line class in (4.8), before any choice of marking. -/
def baseOrbit (z : admissiblePoints s O) : O.points :=
  ((datumEquiv hs J.slice hb).symm z).1

/-- Apply the row tests to the unique line represented by a bundle class. -/
def label (z : admissiblePoints s O) : MarkedPoint :=
  Stabilizer.encode J hb hc ((datumEquiv hs J.slice hb).symm z)

theorem baseOrbit_datum (e : Stabilizer.Data s O) :
    baseOrbit hs hb J (datumEquiv hs J.slice hb e) = e.1 := by
  rw [baseOrbit,Equiv.symm_apply_apply]

theorem label_datum (e : Stabilizer.Data s O) :
    label hs hb J hc (datumEquiv hs J.slice hb e) = Stabilizer.encode J hb hc e := by
  rw [label,Equiv.symm_apply_apply]

theorem label_forget (z : admissiblePoints s O) :
    forgetPoint (label hs hb J hc z) = (baseOrbit hs hb J z).val :=
  Stabilizer.encode_orbit J hb hc _

theorem label_injective : Function.Injective (label hs hb J hc) :=
  (Stabilizer.encode_injective J hb hc).comp (datumEquiv hs J.slice hb).symm.injective

theorem label_read (e : Cycle.Datum s (O.matrix i)) {E : ILS}
    (hr : Reading s (O.matrix i) E η e.action) (hf : Fits C (O.matrix i) E)
    (ht : MYD.Typed b E) :
    label hs hb J hc (datumEquiv hs J.slice hb ⟨i,e⟩) = E.marked := by
  rw [label_datum]
  exact Cycle.Datum.independent hb (J.slice i) (O.column i i.prop).nilpotent hc e hr hf ht

end BMSZ.Homogeneous
