import CombUnipotent.Analysis.IntegralLeviCompare

/-! # One-dimensional split torus paths inside the matrix stabilizer -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal Graded BMSZ.Orbit.MYD _root_.ILS
open scoped Classical
universe u
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {x : Module.End ℂ V}
  {η : G →* ℂ} {E F : ILS} {b : Kind} {χ : G → ℂ}
  {A B : isotropy C x →* ℂ} {g : V ≃ₗ[ℂ] V}

variable {l : ℕ} {R : StringFamily C l} (H : Frame R)
  {i : Fin l} {v w : (R.M i).V}
  (hd : (R.M i).space.d = -1) (hv : (R.M i).space.S v = v)
  (hw : (R.M i).space.S w = -w) (he : (R.M i).space.B w v = 1)
open Graded.Levi

open Filter
open scoped Topology

def unitStep (z : ℂ) : ℂˣ := if h : 1+z ≠ 0 then Units.mk0 (1+z) h else 1

theorem step_one : unitStep 0 = 1 := by
  apply Units.ext
  simp [unitStep]

theorem step_deriv : UnitDerivative (fun z ↦ (unitStep z).val) 1 := by
  have hd : UnitDerivative (fun z : ℂ ↦ 1+z) 1 :=
    ⟨add_zero _,(hasDerivAt_id' _).const_add 1⟩
  apply hd.congr
  filter_upwards [hd.derivative.continuousAt.eventually_ne (y := 0) (by simp)] with z hz
  rw [unitStep,dite_eq_left hz]
  rfl

omit [FiniteDimensional ℂ V] in
theorem factor_scale (z : ℂˣ) (x : V) (φ : Module.Dual ℂ V) :
    φ ((H.factor i (scalePair hd hv hw he z)).val x) =
      φ x + ((z.val-1) * φ (H.replace i (plusMap (R.M i).space v w) x) +
      (z.val⁻¹-1) * φ (H.replace i (minusMap (R.M i).space v w) x)) := by
  let q := scalePair hd hv hw he z
  change φ ((H.factor i q).val.toLinearMap x) = _
  rw [H.factor_affine]
  change φ ((1 + H.replace i (changeMap (R.M i).space v w (z.val-1) (z.val⁻¹-1) - 1)) x) = _
  rw [changeMap,add_assoc,add_sub_cancel_left,map_add,map_smul,map_smul]
  simp [LinearMap.add_apply,LinearMap.smul_apply]

omit [FiniteDimensional ℂ V] in
theorem factor_velocity {r : ℂ → ℂˣ} {a : ℂ} (h : UnitDerivative (fun z ↦ (r z).val) a) :
    Velocity (fun z ↦ H.factor i (scalePair hd hv hw he (r z)))
      (a • H.replace i (plusMap (R.M i).space v w - minusMap (R.M i).space v w)) := by
  intro x φ
  simp_rw [factor_scale]
  have h₁ := (h.derivative.sub_const 1).mul_const (φ (H.replace i (plusMap (R.M i).space v w) x))
  have h₂ := (h.inverse.derivative.sub_const 1).mul_const
    (φ (H.replace i (minusMap (R.M i).space v w) x))
  convert (h₁.fun_add h₂).const_add (φ x) using 1
  simp only [map_sub,LinearMap.sub_apply,LinearMap.smul_apply,map_smul,smul_eq_mul]
  ring

omit [FiniteDimensional ℂ V] in
theorem scale_agree (e f : Datum s H.X) {j k : ℤ}
    (h₁ : ∀ z, e.twist (H.factor i (scalePair hd hv hw he z)) = z.val ^ j)
    (h₂ : ∀ z, f.twist (H.factor i (scalePair hd hv hw he z)) = z.val ^ k) : j = k := by
  let r (z : ℂ) := H.factor i (scalePair hd hv hw he (unitStep z))
  have h₀ : r 0 = 1 := by
    change H.factor i (scaleTorus hd hv hw he (unitStep 0)) = 1
    rw [step_one,map_one,map_one]
  have h₃ : HasDerivAt (fun z ↦ e.twist (r z)) (j:ℂ) 0 := by
    unfold r
    simp_rw [h₁]
    simpa using (step_deriv.intPow j).derivative
  have h₄ : HasDerivAt (fun z ↦ f.twist (r z)) (k:ℂ) 0 := by
    unfold r
    simp_rw [h₂]
    simpa using (step_deriv.intPow k).derivative
  have h₅ := factor_velocity H hd hv hw he step_deriv
  rw [one_smul] at h₅
  have h₆ := factor_velocity H hd hv hw he (r := fun z ↦ (unitStep z)⁻¹) (a := -1)
    (by simp_rw [Units.val_inv_eq_inv_val];exact step_deriv.inverse)
  have eq (z : ℂ) : H.factor i (scalePair hd hv hw he (unitStep z)⁻¹) = (r z)⁻¹ := by
    change H.factor i (scaleTorus hd hv hw he (unitStep z)⁻¹) =
      (H.factor i (scaleTorus hd hv hw he (unitStep z)))⁻¹
    rw [map_inv,map_inv]
  simp_rw [eq,neg_one_smul] at h₆
  exact_mod_cast e.same_derivative f h₀ h₅ h₆ h₃ h₄

end BMSZ.Analysis.SectionTen.Moment.Cycle
