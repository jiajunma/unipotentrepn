import CombUnipotent.Theory.WavefrontKChange
import CombUnipotent.Theory.WavefrontKDet

/-! # The absolute Jacobian of a change of section -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {c : ℝ≥0}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel flagTopology

theorem change_quotient (a b : FlagVelocity C P) (x y : realRadical C P)
    (k : compactFix C P)
    (h : compactConj k.val (b.lift y).val - (a.lift x).val ∈ parabolicLie C P) :
    a.quotient x = radicalConj k (b.quotient y) := by
  have d := compactConj_parabolic k (b.correction y)
  rw [map_sub,compactConj_lift] at d
  have t := (parabolicLie C P).add_mem h (a.correction x)
  rw [sub_add_sub_cancel] at t
  apply sub_eq_zero.mp
  apply compactLift_zero
  rw [map_sub]
  simpa only [sub_sub_sub_cancel_left] using (parabolicLie C P).sub_mem d t

theorem change_jacobian (a b : FlagVelocity C P) (k : compactFix C P)
    (L : realRadical C P →L[ℝ] realRadical C P)
    (h : ∀ y, a.quotient (L y) = radicalConj k (b.quotient y)) :
    a.jacobian * |LinearMap.det L.toLinearMap| = b.jacobian := by
  have d : a.quotient.toLinearMap.comp L.toLinearMap =
      (radicalConj k).toLinearEquiv.toLinearMap.comp b.quotient.toLinearMap :=
    LinearMap.ext h
  have e := congrArg (fun f ↦ |LinearMap.det f|) d
  rw [LinearMap.det_comp,LinearMap.det_comp,abs_mul,abs_mul,radicalConj_det,one_mul] at e
  exact e

end BMSZ.Theory.WavefrontRow.Incidence.Germs
