import CombUnipotent.Theory.GoodIntegralOscillatorTubeFiniteDet

/-! # Right finite coefficients of the defining action and the compact graph -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


namespace Tube
open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient)
open Fischer Fischer.Skew Fischer.Skew.Compact Fischer.Skew.Compact.Casimir
open ClassicalGroup.Family.SiegelFactors

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}
open SiegelSeed
open scoped Matrix
open Analysis.OpenCell.Compact
open Analysis.Polar.Lie (real)
open ClassicalSpace
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large
open Complex (I)
open Analysis.Symplectic.OrthogonalSum

namespace GradeBasis
variable (e : GradeBasis R n)
variable (u : F.Coordinates k)

open Analysis.Polar.Lie (mat_cont)
open scoped Matrix.Norms.Operator

theorem coefficient (f : R.V →ₗ[ℂ] ℂ) (v : R.V) :
    FiniteFunction (fun a : R.native.K ↦ f ((rep R a.val⁻¹).val v)) := by
  constructor
  · let l : End ℂ R.V →ₗ[ℂ] ℂ := f.comp (LinearMap.applyₗ v)
    let m := LinearMap.toContinuousLinearMap
      ((l.restrictScalars ℝ).comp (Polar.Lie.matrices R.space).symm.toLinearMap)
    have he (a : R.native.K) : m (R.native.represent a.val⁻¹) =
        f ((rep R a.val⁻¹).val v) := by
      let D := (rep R a.val⁻¹).val.toLinearMap
      change f (((Polar.Lie.matrices R.space).symm (Polar.Lie.matrices R.space D)) v) = _
      rw [AlgEquiv.symm_apply_apply]
      rfl
    simp_rw [← he]
    have hc : Continuous R.native.represent :=
      (mat_cont R.matrix R.native.native).comp R.native.cover.cont
    exact m.continuous.comp (hc.comp continuous_subtypeVal.inv)
  let l : (R.V →ₗ[ℂ] ℂ) →ₗ[ℂ] (R.native.K → ℂ) :=
    LinearMap.pi fun a ↦ LinearMap.applyₗ ((rep R a.val⁻¹).val v)
  refine ⟨l.range,Module.Finite.range _,fun k ↦ ?_⟩
  refine ⟨f.comp (rep R k.val⁻¹).val.toLinearMap,?_⟩
  funext x
  change _ = f ((rep R (x.val * k.val)⁻¹).val v)
  rw [mul_inv_rev,map_mul]
  rfl

theorem entries (T : R.V →ₗ[ℂ] Vec n) (i j : Point (Fin n)) :
    FiniteFunction (fun x : R.native.K ↦ (e.frame u).block T x.val i j) := by
  simp only [SiegelGraph.Frame.entry]
  exact coefficient ((LinearMap.proj i).comp T) _

theorem bottom_finite (i j : Point (Fin n)) :
    FiniteFunction (fun x ↦ (e.bottom u x)⁻¹ i j) := by
  have he (x : R.native.K) : (e.bottom u x).det = (Quat.det R x)⁻¹ := e.character u x
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,he,inv_inv,Matrix.smul_apply,smul_eq_mul]
  exact (FiniteFunction.character _ (Quat.continuous R)).mul
    (FiniteFunction.adjugate (M := e.bottom u) (e.entries u e.lower) i j)

theorem graph_finite (i j : Point (Fin n)) :
    FiniteFunction (fun x ↦ e.Z u x i j) := by
  simp only [Z,Matrix.mul_apply]
  exact FiniteFunction.sum _ _ fun t ↦ (e.entries u e.upper i t).mul (e.bottom_finite u t j)

end GradeBasis
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
