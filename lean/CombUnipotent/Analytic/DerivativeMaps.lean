import CombUnipotent.Analytic.UnitGerms
import CombUnipotent.Analytic.UnitExponentialChart
import CombUnipotent.Analytic.UnitPeriods

/-! # Composition, inner derivatives and central exponential curves -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie

theorem unit_derivative_comp {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S] (φ : Rˣ →* Sˣ) (A : R →L[ℂ] S)
    (h : UnitDerivative φ A) {T : Type*} [NormedRing T] [NormedAlgebra ℂ T] [CompleteSpace T]
    (ψ : Sˣ →* Tˣ) (B : S →L[ℂ] T) (k : UnitDerivative ψ B) :
    UnitDerivative (ψ.comp φ) (B.comp A) := by
  unfold UnitDerivative at h k ⊢
  have h1 : unitExtension φ (1 : R) = (1 : S) := by
    simpa using extension_on_unit φ (1 : Rˣ)
  have k' : HasFDerivAt (unitExtension ψ) B (unitExtension φ (1 : R)) := by
    rw [h1]
    exact k
  have hc : HasFDerivAt (unitExtension ψ ∘ unitExtension φ) (B.comp A) (1 : R) :=
    HasFDerivAt.comp (x := (1 : R)) k' h
  apply hc.congr_of_eventuallyEq
  filter_upwards [Units.isOpen.mem_nhds (isUnit_one : IsUnit (1 : R))] with x hx
  change IsUnit x at hx
  change unitExtension (ψ.comp φ) (↑hx.unit : R) =
    unitExtension ψ (unitExtension φ (↑hx.unit : R))
  rw [extension_on_unit (ψ.comp φ) hx.unit, extension_on_unit φ hx.unit,
    extension_on_unit ψ (φ hx.unit)] <;> rfl

theorem unit_adjoint_center_test {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (u : Rˣ) :
    u ∈ Subgroup.center Rˣ ↔ ∀ x : R, Commute (u : R) x := by
  constructor
  · intro hu x
    refine (fixed_unit_iff u x).mp ?_
    apply unit_exp_line_unique
    refine Filter.Eventually.of_forall (fun t => ?_)
    rw [← map_smul, unit_exp_conjugate]
    have hh : unitExp (t • x) * u = u * unitExp (t • x) :=
      (Subgroup.mem_center_iff.mp hu) (unitExp (t • x))
    calc
      u * unitExp (t • x) * u⁻¹ =
          unitExp (t • x) * u * u⁻¹ := by rw [← hh]
      _ = unitExp (t • x) := by simp [mul_assoc]
  · intro h
    rw [Subgroup.mem_center_iff]
    intro v
    change v * u = u * v
    apply Units.ext
    simpa using (h (v : R)).eq.symm

theorem unit_composite_kernel {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S] (φ : Rˣ →* Sˣ) (A : R →L[ℂ] S)
    (ha : ∀ x, φ (unitExp x) = unitExp (A x)) (x : R) :
    A x = 0 ↔ ∀ᶠ t : ℂ in 𝓝 0, unitExp (t • x) ∈ φ.ker := by
  constructor
  · intro hAx
    filter_upwards [] with t
    rw [MonoidHom.mem_ker, ha, map_smul, hAx, smul_zero, unit_exp_zero]
  · intro h
    apply unit_exp_line_unique (R := S)
    filter_upwards [h] with t ht
    rw [MonoidHom.mem_ker] at ht
    rw [← map_smul, ← ha, ht, smul_zero, unit_exp_zero]

theorem unit_inner_derivative {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [FiniteDimensional ℂ R] (u : Rˣ) :
    UnitDerivative (MulAut.conj u).toMonoidHom ((unitAdj R u).toContinuousLinearEquiv : R →L[ℂ] R) := by
  unfold UnitDerivative
  have hA :=
    ContinuousLinearMap.hasFDerivAt
      ((unitAdj R u).toContinuousLinearEquiv : R →L[ℂ] R) (x := (1 : R))
  refine hA.congr_of_eventuallyEq ?_
  filter_upwards [Units.isOpen.mem_nhds
    (show (1 : R) ∈ {x : R | IsUnit x} from isUnit_one)] with x hx
  have hxu : IsUnit x := hx
  have hvx : (↑hxu.unit : R) = x := rfl
  have H : unitAdj R u x =
      unitExtension (MulAut.conj u).toMonoidHom x := by
    calc
      unitAdj R u x = unitAdj R u (↑hxu.unit : R) :=
        (congrArg (fun y : R => unitAdj R u y) hvx).symm
      _ = unitExtension (MulAut.conj u).toMonoidHom (↑hxu.unit : R) :=
        (extension_on_unit (MulAut.conj u).toMonoidHom hxu.unit).symm
      _ = unitExtension (MulAut.conj u).toMonoidHom x :=
        congrArg (fun y : R => unitExtension (MulAut.conj u).toMonoidHom y) hvx
  first
  | exact H
  | exact H.symm

end BMSZ.Counting.Analytic
