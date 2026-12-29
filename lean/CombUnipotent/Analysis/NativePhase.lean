import CombUnipotent.Analysis.NativeOrbit
import CombUnipotent.Analysis.NativeOscillator
import CombUnipotent.Analysis.OpenCellCompactOneParamAll

/-!
# The oscillator on one-parameter subgroups of a classical cover

The real phase matrix comes from precomposing the Hom space by the
inverse of the defining matrix. Extend it by the identity on the center.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

open Symplectic Heisenberg OpenCell
open scoped ContDiff

variable {l : ℕ} {S A : ClassicalGroup} (P : SchrödingerPair S A)

def phaseCoordinates (l : ℕ) : (Phase l × ℝ) ≃ₗ[ℝ] Parameters l where
  toFun z := (fun i ↦ z.1 (i,true), fun i ↦ z.1 (i,false), z.2)
  invFun x := (join x.1 x.2.1, x.2.2)
  left_inv z := by
    ext i
    · obtain ⟨i, b⟩ := i
      cases b <;> rfl
    · rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def phaseMatrix : S.G →* (Phase P.dim →L[ℝ] Phase P.dim) where
  toFun g := LinearMap.toContinuousLinearMap
    (P.model.basis.act (pair P.model.howe (S.native.defining.data.rep g) 1))
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    change P.model.basis.act (pair P.model.howe (S.native.defining.data.rep 1) 1) x = x
    rw [map_one]
    exact P.model.basis.act_one x
  map_mul' g h := by
    apply ContinuousLinearMap.ext
    intro x
    change P.model.basis.act (pair P.model.howe (S.native.defining.data.rep (g*h)) 1) x =
      P.model.basis.act (pair P.model.howe (S.native.defining.data.rep g) 1)
        (P.model.basis.act (pair P.model.howe (S.native.defining.data.rep h) 1) x)
    rw [map_mul, ← P.model.basis.act_mul, ← pair_mul, one_mul]

theorem phaseMatrix_continuous : Continuous P.phaseMatrix := by
  apply continuous_clm_apply.mpr
  intro x
  let D := P.model.basis
  let m := LinearMap.toMatrix S.space.polarBasis S.space.polarBasis
  let u : Module.End ℂ S.V →ₗ[ℂ] (S.V →ₗ[ℂ] A.V) :=
    LinearMap.llcomp ℂ S.V S.V A.V (D.vec x)
  let R := Symplectic.realPart.comp ((D.e.symm.toLinearMap.comp
    (u.comp m.symm.toLinearMap)).restrictScalars ℝ)
  have h := (S.native.native.continuous.comp S.native.cover.cont).comp continuous_inv
  refine (R.continuous_of_finiteDimensional.comp h).congr fun g ↦ ?_
  change Symplectic.realPart (D.e.symm ((D.vec x).comp
    (m.symm (m (S.matrix.rep (S.native.cover.proj g⁻¹)).val.toLinearMap)))) = _
  rw [m.symm_apply_apply, map_inv, map_inv]
  rfl

def phaseAction : S.G →* (Parameters P.dim →L[ℝ] Parameters P.dim) where
  toFun g := LinearMap.toContinuousLinearMap <| (phaseCoordinates P.dim).toLinearMap.comp
    (((P.phaseMatrix g).toLinearMap.prodMap (LinearMap.id (M := ℝ))).comp
      (phaseCoordinates P.dim).symm.toLinearMap)
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    let e := phaseCoordinates P.dim
    change e (P.phaseMatrix 1 (e.symm x).1, (e.symm x).2) = x
    rw [map_one]
    exact e.apply_symm_apply x
  map_mul' g h := by
    apply ContinuousLinearMap.ext
    intro x
    let e := phaseCoordinates P.dim
    let y := e.symm x
    change e (P.phaseMatrix (g*h) y.1, y.2) =
      e (P.phaseMatrix g (e.symm (e (P.phaseMatrix h y.1,y.2))).1,
        (e.symm (e (P.phaseMatrix h y.1,y.2))).2)
    rw [map_mul, LinearEquiv.symm_apply_apply]
    rfl

theorem phaseAction_continuous : Continuous P.phaseAction := by
  apply continuous_clm_apply.mpr
  intro x
  let e := phaseCoordinates P.dim
  exact e.continuous_of_finiteDimensional.comp
    ((P.phaseMatrix_continuous.clm_apply (continuous_const (y := (e.symm x).1))).prodMk
      (continuous_const (y := (e.symm x).2)))

theorem phaseAction_lift (g : S.G) (z : Parameters P.dim) :
    (P.ω.atPoint (g,1)).sym (coordinates P.dim z) = coordinates P.dim (P.phaseAction g z) := by
  have h := P.model.implements (g,1) (join z.1 z.2.1) z.2.2
  simp only [map_one] at h
  exact h

/-- No compactness or semisimplicity restriction on the one-parameter subgroup. -/
theorem oscillator_smooth (p : ℝ → S.G) (hp : Compact.Direction p) :
    Closure.Smooth (fun t ↦ (Symplectic.target P.ω).act (p t)) := by
  apply implementer_smooth (fun t ↦ P.ω.atPoint (p t,1)) (P.phaseAction ∘ p)
  · intro u
    rw [hp.zero]
    exact P.ω.one u
  · intro t s u
    rw [hp.add]
    simpa using P.ω.mul (p t,1) (p s,1) u
  · exact fun u ↦ (P.ω.strong u).comp (hp.cont.prodMk continuous_const)
  · exact Compact.OneParam.smooth _ P.phaseAction_continuous hp
  · exact fun t ↦ P.phaseAction_lift (p t)

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
