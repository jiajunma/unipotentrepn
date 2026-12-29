import CombUnipotent.Homogeneous.OrbitLine

/-! # The integral and complex classes of admissible lines, including their character and rank -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}

open ClassicalSpace.PolarOrbit.Infinitesimal Graded
variable {O : OrbitRanks V xs} {i : O.points}

variable [FiniteDimensional ℂ V] (hs : AC.ClassicalCover s)

open scoped TensorProduct

theorem orbitLine_class (e : Cycle.Datum s (O.matrix i)) :
    fibreOrder (classical_family O hs) ((familyBundles s O).bundle (orbitLine hs e)) =
      Stabilizer.atom e := by
  rw [fibreOrder_apply,orbitLine_fibre]
  rfl

theorem orbitLine_inverse (e : Cycle.Datum s (O.matrix i)) :
    (fibreOrder (classical_family O hs)).symm (Stabilizer.atom e) =
      (familyBundles s O).bundle (orbitLine hs e) :=
  (fibreOrder (classical_family O hs)).symm_apply_eq.mpr (orbitLine_class hs e).symm

theorem orbitLine_weak (e : Cycle.Datum s (O.matrix i)) :
    (familyBundles s O).weak ((familyBundles s O).bundle (orbitLine hs e)) =
      Finsupp.single i 1 := by
  rw [← fibreOrder_rank (classical_family O hs),orbitLine_class]
  exact Stabilizer.weak_atom e

theorem orbitLine_trace (e : Cycle.Datum s (O.matrix i)) (g : Stabilizer.groupAt s O i) :
    Stabilizer.traceAt (fibreOrder (classical_family O hs)
      ((familyBundles s O).bundle (orbitLine hs e))) i g = e.action g.val := by
  rw [orbitLine_class]
  exact Stabilizer.trace_atom e g

theorem orbitLine_nonneg (e : Cycle.Datum s (O.matrix i)) :
    0 ≤ (familyBundles s O).bundle (orbitLine hs e) := by
  rw [← map_le_map_iff (fibreOrder (classical_family O hs)),map_zero,orbitLine_class]
  exact Stabilizer.ofAction_nonneg (Stabilizer.line_regular e)

theorem orbitLine_complex (e : Cycle.Datum s (O.matrix i)) :
    fibreComplex (classical_family O hs) (pureBundle (familyBundles s O) (orbitLine hs e)) =
      (1 : ℂ) ⊗ₜ[ℤ] Stabilizer.atom e := by
  exact (fibreComplex_tmul (classical_family O hs) _ _).trans
    (congrArg (fun a ↦ (1 : ℂ) ⊗ₜ[ℤ] a) (orbitLine_class hs e))

end BMSZ.Homogeneous
