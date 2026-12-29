import CombUnipotent.Analytic.UnitGerms
import CombUnipotent.Analytic.UnitExponentialChart
import CombUnipotent.Analytic.UnitPeriods
import CombUnipotent.Analytic.UnitCurveIntegration

/-! # Differentiability and continuity on the open unit locus -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie

theorem unit_derivative_id {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] :
    UnitDerivative (MonoidHom.id Rˣ) (ContinuousLinearMap.id ℂ R) := by
  unfold UnitDerivative
  apply (ContinuousLinearMap.id ℂ R).hasFDerivAt.congr_of_eventuallyEq
  have hopen : IsOpen {x : R | IsUnit x} := Units.isOpen
  filter_upwards [hopen.mem_nhds (show IsUnit (1 : R) from isUnit_one)] with x hx
  change IsUnit x at hx
  obtain ⟨v, rfl⟩ := hx
  exact extension_on_unit (MonoidHom.id Rˣ) v

theorem unit_hom_continuous {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S] (φ : Rˣ →* Sˣ) (A : R →L[ℂ] S)
    (h : UnitDerivative φ A) :
    Continuous φ := by
  apply continuous_of_continuousAt_one φ
  apply Units.isOpenEmbedding_val.isInducing.continuousAt_iff.mpr
  have he : (Units.val : Sˣ → S) ∘ φ =
      unitExtension φ ∘ (Units.val : Rˣ → R) := by
    funext u
    exact (extension_on_unit φ u).symm
  rw [he]
  unfold UnitDerivative at h
  have ht : ContinuousAt (unitExtension φ) (Units.val (1 : Rˣ)) :=
    h.continuousAt
  exact ht.comp Units.continuous_val.continuousAt

theorem unit_hom_injective_derivative {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S] (φ : Rˣ →* Sˣ)
    (A : R →L[ℂ] S) (ha : ∀ x, φ (unitExp x) = unitExp (A x)) (hi : Function.Injective φ) :
    Function.Injective A := by
  intro x y hxy
  apply unit_exp_line_unique
  refine Filter.Eventually.of_forall fun t => ?_
  apply hi
  simp only [ha, map_smul, hxy]

theorem unit_extension_differentiable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S] (φ : Rˣ →* Sˣ)
    (A : R →L[ℂ] S) (h : UnitDerivative φ A) (u : Rˣ) :
    DifferentiableAt ℂ (unitExtension φ) (u : R) := by
  have hd : DifferentiableAt ℂ (unitExtension φ) ((↑u⁻¹ : R) * (u : R)) := by
    rw [Units.inv_mul]
    exact (show HasFDerivAt (unitExtension φ) A 1 from h).differentiableAt
  have ht : DifferentiableAt ℂ (fun x : R => (↑u⁻¹ : R) * x) (u : R) :=
    differentiableAt_id.const_mul (↑u⁻¹ : R)
  apply ((hd.comp (u : R) ht).const_mul (↑(φ u) : S)).congr_of_eventuallyEq
  have hopen : IsOpen {x : R | IsUnit x} := Units.isOpen
  filter_upwards [hopen.mem_nhds u.isUnit] with x hx
  change IsUnit x at hx
  change unitExtension φ (↑hx.unit : R) =
    (↑(φ u) : S) * unitExtension φ (↑(u⁻¹ * hx.unit) : R)
  rw [extension_on_unit, extension_on_unit]
  exact congrArg (fun z : Sˣ => (z : S))
    (show φ hx.unit = φ u * φ (u⁻¹ * hx.unit) by
      rw [← map_mul, mul_inv_cancel_left])

theorem unit_exp_algebra_center {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (x : R) (hx : ∀ y : R, Commute x y) :
    unitExp x ∈ Subgroup.center Rˣ := by
  rw [Subgroup.mem_center_iff]
  intro u
  have h := unit_exp_conjugate u x
  rw [(fixed_unit_iff u x).mpr (hx (u : R)).symm] at h
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using
    congrArg (fun z : Rˣ => z * u) h.symm

theorem unit_hom_curve_unique {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S] (φ : Rˣ →* Sˣ) (x : R) {v : S}
    (he : ∀ᶠ z : ℂ in 𝓝 0, φ (unitExp (z • x)) = unitExp (z • v)) :
    HasDerivAt (unitCurve φ x) v 0 := by
  apply (unit_exp_deriv_line v).congr_of_eventuallyEq
  filter_upwards [he] with z hz
  first
  | exact congrArg Units.val hz
  | exact (congrArg Units.val hz).symm

theorem extension_left_germ {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S] (φ : Rˣ →* Sˣ) (u : Rˣ) :
    unitExtension φ =ᶠ[𝓝 (u : R)] fun x => (↑(φ u) : S) * unitExtension φ ((↑u⁻¹ : R) * x) := by
  filter_upwards [show {x : R | IsUnit x} ∈ 𝓝 (u : R) from
    Units.isOpen.mem_nhds u.isUnit] with x hx
  change IsUnit x at hx
  change unitExtension φ (↑hx.unit : R) =
    (↑(φ u) : S) * unitExtension φ (↑(u⁻¹ * hx.unit) : R)
  rw [extension_on_unit φ hx.unit, extension_on_unit φ (u⁻¹ * hx.unit),
    ← Units.val_mul, ← map_mul, mul_inv_cancel_left]

end BMSZ.Counting.Analytic
