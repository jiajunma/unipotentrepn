import CombUnipotent.Analytic.UnitCurveIntegration
import CombUnipotent.Analytic.UnitPathConnected
import CombUnipotent.Analytic.UnitData
import CombUnipotent.Analytic.UnitHomGerms

/-! # Reading a differential through any local logarithm -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie

theorem unit_exp_coordinate_derivative {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S]
    (A : R →L[ℂ] S) (l : R → R) (hl : l 1 = 0) (hd : HasFDerivAt l (ContinuousLinearMap.id ℂ R) 1) :
    HasFDerivAt (fun x => NormedSpace.exp (A (l x))) A 1 := by
  have hAl : HasFDerivAt (A ∘ l) A 1 := by
    simpa using A.hasFDerivAt.comp (1 : R) hd
  have h0 : (A ∘ l) 1 = 0 := by
    simp [hl]
  have hg : HasFDerivAt NormedSpace.exp (ContinuousLinearMap.id ℂ S) ((A ∘ l) 1) := by
    rw [h0]
    exact hasFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := S)
  have hcomp := hg.comp (1 : R) hAl
  simpa [Function.comp_def] using hcomp

theorem unit_extension_exp_germ {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S] (φ : Rˣ →* Sˣ) (A : R →L[ℂ] S)
    (ha : ∀ x, φ (unitExp x) = unitExp (A x)) (l : R → R)
    (hi : ∀ᶠ x in 𝓝 (1 : R), NormedSpace.exp (l x) = x) :
    unitExtension φ =ᶠ[𝓝 (1 : R)] (fun x => NormedSpace.exp (A (l x))) := by
  filter_upwards [hi] with x hx
  calc
    unitExtension φ x = unitExtension φ (↑(unitExp (l x)) : R) :=
      congrArg (unitExtension φ) hx.symm
    _ = ↑(φ (unitExp (l x))) := extension_on_unit φ (unitExp (l x))
    _ = ↑(unitExp (A (l x))) :=
      congrArg (fun v : Sˣ => (v : S)) (ha (l x))
    _ = NormedSpace.exp (A (l x)) := rfl

theorem unit_inverse_exp {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] {S : Type*}
    [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S] (σ : Rˣ ≃* Sˣ) (A : R ≃L[ℂ] S)
    (ha : ∀ x, σ (unitExp x) = unitExp (A x)) (y : S) :
    σ.symm (unitExp y) = unitExp (A.symm y) := by
  apply σ.injective
  rw [σ.apply_symm_apply, ha, A.apply_symm_apply]

end BMSZ.Counting.Analytic
