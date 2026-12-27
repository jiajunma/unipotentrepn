import CombUnipotent.Analysis.BalancedVacuumPolar
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Positive powers in the real classical group -/

noncomputable section
namespace BMSZ.ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {n : ℕ} {a : C.realGroup}

/-- Positive spectrum, without a choice of ordering. -/
structure PositiveDiagonal {C : ClassicalSpace V} (a : C.realGroup) (n : ℕ) where
  b : Module.Basis (Fin n) ℂ V
  d : Fin n → ℝ
  pos : ∀ i, 0 < d i
  eigen : ∀ i, a.val (b i) = (d i : ℂ) • b i

namespace PositiveDiagonal
variable (D : PositiveDiagonal a n)

def scale (t : ℝ) : Module.End ℂ V :=
  D.b.constr ℂ (fun i ↦ ((D.d i ^ t : ℝ) : ℂ) • D.b i)

theorem scale_basis (t : ℝ) (i : Fin n) :
    D.scale t (D.b i) = ((D.d i ^ t : ℝ) : ℂ) • D.b i := by
  simp [scale]

theorem scale_zero : D.scale 0 = 1 := by
  apply D.b.ext
  intro i
  rw [scale_basis, Real.rpow_zero, Complex.ofReal_one, one_smul]
  rfl

theorem scale_add (s t : ℝ) :
    D.scale (s+t) = D.scale s * D.scale t := by
  apply D.b.ext
  intro i
  rw [mul_apply_eq_comp, scale_basis, scale_basis, map_smul, scale_basis, smul_smul,
    Real.rpow_add (D.pos i), Complex.ofReal_mul, mul_comm]

theorem scale_eigen (t : ℝ) (r : ℝ) (x : V) (hx : a.val x = (r : ℂ) • x) :
    D.scale t x = ((r ^ t : ℝ) : ℂ) • x := by
  have hc (i : Fin n) : (D.b.coord i).comp a.val.toLinearMap =
      (D.d i : ℂ) • D.b.coord i := by
    apply D.b.ext
    intro j
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, D.eigen, map_smul, LinearMap.smul_apply]
    by_cases h : i = j
    · rw [h]
    · simp [Module.Basis.coord_apply, h]
  conv_lhs => rw [← D.b.sum_repr x]
  conv_rhs => rw [← D.b.sum_repr x]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, scale_basis, smul_comm]
  by_cases hi : D.b.repr x i = 0
  · simp [hi]
  have he := DFunLike.congr_fun (hc i) x
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hx, map_smul, LinearMap.smul_apply,
    Module.Basis.coord_apply, smul_eq_mul, smul_eq_mul] at he
  rw [Complex.ofReal_injective (mul_right_cancel₀ hi he)]

theorem scale_real (t : ℝ) (x : V) : C.J (D.scale t x) = D.scale t (C.J x) := by
  suffices C.J.comp (D.scale t) = (D.scale t).comp C.J from DFunLike.congr_fun this x
  apply D.b.ext
  intro i
  rw [LinearMap.comp_apply, LinearMap.comp_apply, scale_basis, map_smulₛₗ,
    Complex.conj_ofReal, D.scale_eigen t (D.d i)]
  rw [← a.property.2, D.eigen, map_smulₛₗ, Complex.conj_ofReal]

theorem scale_isometry (t : ℝ) (x y : V) :
    C.B (D.scale t x) (D.scale t y) = C.B x y := by
  suffices C.B.compl₁₂ (D.scale t) (D.scale t) = C.B from
    DFunLike.congr_fun (DFunLike.congr_fun this x) y
  apply D.b.ext
  intro i
  apply D.b.ext
  intro j
  change C.B (D.scale t (D.b i)) (D.scale t (D.b j)) = C.B (D.b i) (D.b j)
  rw [scale_basis, scale_basis]
  have he := a.property.1 (D.b i) (D.b j)
  rw [D.eigen, D.eigen] at he
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc] at he ⊢
  by_cases h : C.B (D.b i) (D.b j) = 0
  · rw [h,mul_zero]
  have hid : D.d j * D.d i = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, Complex.ofReal_one]
    exact mul_right_cancel₀ h (he.trans (one_mul _).symm)
  rw [← Complex.ofReal_mul, ← Real.mul_rpow (D.pos j).le (D.pos i).le,
    hid, Real.one_rpow, Complex.ofReal_one, one_mul]

/-- Real powers never leave the group, including for quaternionic J. -/
def power (t : ℝ) : C.realGroup :=
  ⟨{ D.scale t with
      invFun := D.scale (-t)
      left_inv := fun x ↦ by
        change D.scale (-t) (D.scale t x) = x
        rw [← mul_apply_eq_comp, ← scale_add, neg_add_cancel, scale_zero]
        rfl
      right_inv := fun x ↦ by
        change D.scale t (D.scale (-t) x) = x
        rw [← mul_apply_eq_comp, ← scale_add, add_neg_cancel, scale_zero]
        rfl },
    D.scale_isometry t, D.scale_real t⟩

theorem power_zero : D.power 0 = 1 := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  change D.scale 0 x = x
  rw [scale_zero]
  rfl

theorem power_square : D.power (1/2) * D.power (1/2) = a := by
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply D.b.ext
  intro i
  change D.scale (1/2) (D.scale (1/2) (D.b i)) = a.val (D.b i)
  rw [← mul_apply_eq_comp, ← scale_add, add_halves, scale_basis, Real.rpow_one, D.eigen]

theorem power_continuous (x : V) (f : V →ₗ[ℂ] ℂ) :
    Continuous fun t ↦ f ((D.power t).val x) := by
  change Continuous fun t ↦ f (D.scale t x)
  rw [← D.b.sum_repr x]
  simp only [map_sum, map_smul, scale_basis, smul_eq_mul]
  apply continuous_finsetSum
  intro i _
  have hp := D.pos i
  simp_rw [Real.rpow_def_of_pos hp]
  fun_prop


theorem power_conj (ha : C.inverter * a * C.inverter⁻¹ = a⁻¹) (t : ℝ) :
    C.inverter * D.power t * C.inverter⁻¹ = (D.power t)⁻¹ := by
  rw [mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq] at ha
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply D.b.ext
  intro i
  change C.L (D.scale t (D.b i)) = D.scale (-t) (C.L (D.b i))
  have hi : a.val (C.L (D.b i)) = (((D.d i)⁻¹ : ℝ) : ℂ) • C.L (D.b i) := by
    have he := congrArg (fun u : C.realGroup ↦ u.val (D.b i)) ha
    change a.val (C.L (a.val (D.b i))) = C.L (D.b i) at he
    rw [D.eigen, map_smul, map_smul] at he
    rw [Complex.ofReal_inv]
    exact (eq_inv_smul_iff₀ (by exact_mod_cast (D.pos i).ne')).mpr he
  rw [scale_basis, map_smul, D.scale_eigen (-t) _ _ hi, ← Real.rpow_neg_eq_inv_rpow,
    neg_neg]

end PositiveDiagonal
end BMSZ.ClassicalSpace
