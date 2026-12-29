import CombUnipotent.Howe.Grades
import CombUnipotent.Analysis.NativeSmooth

/-!
# The source factor of the real oscillator

In the Hom realization the second member acts by postcomposition.
This is the source analogue of the phase action in NativePhase.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

open Symplectic Heisenberg OpenCell
open scoped ContDiff

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)

def sourcePhaseMatrix : A.G →* (Phase P.dim →L[ℝ] Phase P.dim) where
  toFun g := LinearMap.toContinuousLinearMap
    (P.model.basis.act (pair P.model.howe 1 (A.native.defining.data.rep g)))
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    change P.model.basis.act (pair P.model.howe 1 (A.native.defining.data.rep 1)) x = x
    rw [map_one]
    exact P.model.basis.act_one x
  map_mul' g h := by
    apply ContinuousLinearMap.ext
    intro x
    change P.model.basis.act (pair P.model.howe 1 (A.native.defining.data.rep (g*h))) x =
      P.model.basis.act (pair P.model.howe 1 (A.native.defining.data.rep g))
        (P.model.basis.act (pair P.model.howe 1 (A.native.defining.data.rep h)) x)
    rw [map_mul, ← P.model.basis.act_mul, ← pair_mul, one_mul]

theorem sourcePhaseMatrix_continuous : Continuous P.sourcePhaseMatrix := by
  apply continuous_clm_apply.mpr
  intro x
  let D := P.model.basis
  let m := LinearMap.toMatrix A.space.polarBasis A.space.polarBasis
  let u : Module.End ℂ A.V →ₗ[ℂ] (S.V →ₗ[ℂ] A.V) :=
    (LinearMap.llcomp ℂ S.V A.V A.V).flip (D.vec x)
  let R := Symplectic.realPart.comp ((D.e.symm.toLinearMap.comp
    (u.comp m.symm.toLinearMap)).restrictScalars ℝ)
  have h := A.native.native.continuous.comp A.native.cover.cont
  refine (R.continuous_of_finiteDimensional.comp h).congr fun g ↦ ?_
  change Symplectic.realPart (D.e.symm ((m.symm (m
    (A.matrix.rep (A.native.cover.proj g)).val.toLinearMap)).comp (D.vec x))) = _
  rw [m.symm_apply_apply]
  rfl

def sourcePhaseAction : A.G →* (Parameters P.dim →L[ℝ] Parameters P.dim) where
  toFun g := LinearMap.toContinuousLinearMap <| (phaseCoordinates P.dim).toLinearMap.comp
    (((P.sourcePhaseMatrix g).toLinearMap.prodMap (LinearMap.id (M := ℝ))).comp
      (phaseCoordinates P.dim).symm.toLinearMap)
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    let e := phaseCoordinates P.dim
    change e (P.sourcePhaseMatrix 1 (e.symm x).1, (e.symm x).2) = x
    rw [map_one]
    exact e.apply_symm_apply x
  map_mul' g h := by
    apply ContinuousLinearMap.ext
    intro x
    let e := phaseCoordinates P.dim
    let y := e.symm x
    change e (P.sourcePhaseMatrix (g*h) y.1, y.2) =
      e (P.sourcePhaseMatrix g (e.symm (e (P.sourcePhaseMatrix h y.1,y.2))).1,
        (e.symm (e (P.sourcePhaseMatrix h y.1,y.2))).2)
    rw [map_mul, LinearEquiv.symm_apply_apply]
    rfl

theorem sourcePhaseAction_continuous : Continuous P.sourcePhaseAction := by
  apply continuous_clm_apply.mpr
  intro x
  let e := phaseCoordinates P.dim
  exact e.continuous_of_finiteDimensional.comp
    ((P.sourcePhaseMatrix_continuous.clm_apply (continuous_const (y := (e.symm x).1))).prodMk
      (continuous_const (y := (e.symm x).2)))

theorem sourcePhaseAction_lift (g : A.G) (z : Parameters P.dim) :
    (P.ω.atPoint (1,g)).sym (coordinates P.dim z) = coordinates P.dim (P.sourcePhaseAction g z) := by
  have h := P.model.implements (1,g) (join z.1 z.2.1) z.2.2
  simp only [map_one] at h
  exact h

/-- No compactness or semisimplicity restriction on the one-parameter subgroup. -/
theorem source_oscillator_smooth (p : ℝ → A.G) (hp : Compact.Direction p) :
    Closure.Smooth (fun t ↦ P.sourceOperators (p t)) := by
  apply implementer_smooth (fun t ↦ P.ω.atPoint (1,p t)) (P.sourcePhaseAction ∘ p)
  · intro u
    rw [hp.zero]
    exact P.ω.one u
  · intro t s u
    rw [hp.add]
    simpa using P.ω.mul (1,p t) (1,p s) u
  · exact fun u ↦ (P.ω.strong u).comp (continuous_const.prodMk hp.cont)
  · exact Compact.OneParam.smooth _ P.sourcePhaseAction_continuous hp
  · exact fun t ↦ P.sourcePhaseAction_lift (p t)

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
