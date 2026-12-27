import CombUnipotent.Analysis.SphericalRootsCentral

/-! # First-order operations on paths in the common matrix frame -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Real Polar Polar.Tangent Topology Filter

variable {R : Signature} {m : ℕ}
  {H B : Type*} [Group H] [TopologicalSpace H]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  {K : Subgroup H} {T : Frame R m K B}
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

structure Probe (T : Frame R m K B) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  f : X → H
  cont : Continuous f
  zero : f 0 = 1
  D : X →L[ℝ] B
  deriv : HasStrictFDerivAt (T.ρ ∘ f) D 0

namespace Probe
variable (P : Probe T X)

def tangent := T.read.comp P.D

def chart (T : Frame R m K B) (g : H) := (2 : ℝ)⁻¹ • T.chart g

def param (L : Y →L[ℝ] X) : Probe T Y where
  f := P.f ∘ L
  cont := P.cont.comp L.continuous
  zero := by rw [Function.comp_apply,map_zero,P.zero]
  D := P.D.comp L
  deriv := by
    have h := P.deriv
    rw [← map_zero L] at h
    exact h.comp (f := ⇑L) 0 L.hasStrictFDerivAt

variable [IsTopologicalGroup H]

def mul (Q : Probe T X) : Probe T X where
  f := P.f * Q.f
  cont := P.cont.mul Q.cont
  zero := by rw [Pi.mul_apply,P.zero,Q.zero,mul_one]
  D := P.D + Q.D
  deriv := by
    have he : T.ρ ∘ (P.f * Q.f) = (T.ρ ∘ P.f) * (T.ρ ∘ Q.f) :=
      funext fun _ ↦ map_mul _ _ _
    rw [he]
    apply (P.deriv.mul' Q.deriv).congr_fderiv
    rw [Function.comp_apply,Function.comp_apply,P.zero,Q.zero,map_one,MulOpposite.op_one,
      one_smul,one_smul,add_comm]

omit [IsTopologicalGroup H] in
theorem inv_derivative :
    HasStrictFDerivAt (fun x ↦ T.ρ (P.f x)⁻¹) (-P.D) 0 := by
  have := FiniteDimensional.completeSpace ℝ B
  have hi := hasStrictFDerivAt_ringInverse (𝕜 := ℝ) (1 : Bˣ)
  rw [show ((1:Bˣ) : B) = (T.ρ ∘ P.f) 0 by rw [Function.comp_apply,P.zero,map_one]; rfl] at hi
  have he : (fun x ↦ T.ρ (P.f x)⁻¹) = fun x ↦ Ring.inverse ((T.ρ ∘ P.f) x) :=
    funext fun x ↦ (Ring.inverse_unit (T.ρ.toHomUnits (P.f x))).symm
  rw [he]
  apply (hi.comp (f := T.ρ ∘ P.f) 0 P.deriv).congr_fderiv
  ext x
  simp [ContinuousLinearMap.mulLeftRight_apply]

omit [IsTopologicalGroup H] in
theorem tangent_spec (x : X) : T.Φ (P.tangent x) = P.D x := by
  have h := tangent_mem T.Φ.range P.deriv.hasFDerivAt.differentiableAt
    P.inv_derivative.hasFDerivAt.differentiableAt (by simp [P.zero]) (by simp [P.zero])
    (fun z ↦ by rw [Function.comp_apply,← map_mul,mul_inv_cancel,map_one])
    (fun z ↦ T.span (P.f z)) x
  rw [P.deriv.hasFDerivAt.fderiv] at h
  obtain ⟨y,hy⟩ := h
  rw [tangent,ContinuousLinearMap.comp_apply,← hy,T.read_apply]

omit [IsTopologicalGroup H] in
theorem chart_derivative : HasStrictFDerivAt (chart T ∘ P.f) P.tangent 0 := by
  let l : B →L[ℝ] Space R m := (2:ℝ)⁻¹ • T.read
  have h := l.comp_hasStrictFDerivAt (P.deriv.sub P.inv_derivative)
  apply h.congr_fderiv
  ext x i
  change (2:ℝ)⁻¹ * T.read (P.D x - -P.D x) i = T.read (P.D x) i
  rw [map_sub,map_neg,Pi.sub_apply,Pi.neg_apply]
  ring

omit [IsTopologicalGroup H] in
theorem chart_zero (i : Axes R m) (h : ∀ x, T.chart (P.f x) i = 0)
    (x : X) : P.tangent x i = 0 := by
  let l := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Axes R m ↦ ℝ) i
  have he := l.comp_hasStrictFDerivAt P.chart_derivative
  have hz : l ∘ (chart T ∘ P.f) = fun _ ↦ (0 : ℝ) := by
    funext y
    change (2:ℝ)⁻¹ * T.chart (P.f y) i = 0
    rw [h,mul_zero]
  rw [hz] at he
  have hh := he.hasFDerivAt.fderiv
  rw [fderiv_const_apply] at hh
  exact (DFunLike.congr_fun hh x).symm

theorem tangent_mul (Q : Probe T X) (x : X) :
    (P.mul Q).tangent x = P.tangent x + Q.tangent x :=
  T.read.map_add _ _

omit [IsTopologicalGroup H] in
theorem tangent_param (L : Y →L[ℝ] X) (y : Y) :
    (P.param L).tangent y = P.tangent (L y) := rfl

end Probe
end BMSZ.Analysis.Positive.ClassicalRoots
