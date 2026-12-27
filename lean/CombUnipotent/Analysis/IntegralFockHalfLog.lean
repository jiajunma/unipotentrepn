import CombUnipotent.Analysis.IntegralFockHalfCompact

/-! # Logarithms of positive real axes -/

noncomputable section
namespace BMSZ.ClassicalSpace.PositiveDiagonal
open Real Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {n : ℕ} {a : C.realGroup} (D : PositiveDiagonal a n)

def tangent : End ℂ V :=
  D.b.constr ℂ (fun i ↦ (log (D.d i) : ℂ) • D.b i)

theorem tangent_basis (i : Fin n) :
    D.tangent (D.b i) = (log (D.d i) : ℂ) • D.b i := by simp [tangent]

theorem tangent_eigen (r : ℝ) (x : V) (hx : a.val x = (r : ℂ) • x) :
    D.tangent x = (log r : ℂ) • x := by
  have hc (i : Fin n) : (D.b.coord i).comp a.val.toLinearMap =
      (D.d i : ℂ) • D.b.coord i := by
    apply D.b.ext
    intro j
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, D.eigen, map_smul, LinearMap.smul_apply]
    by_cases h : i = j
    · rw [h]
    · simp [Basis.coord_apply,h]
  conv_lhs => rw [← D.b.sum_repr x]
  conv_rhs => rw [← D.b.sum_repr x]
  rw [map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul,tangent_basis,smul_comm]
  by_cases hi : D.b.repr x i = 0
  · simp [hi]
  have he := DFunLike.congr_fun (hc i) x
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hx, map_smul, LinearMap.smul_apply,
    Basis.coord_apply, smul_eq_mul, smul_eq_mul] at he
  rw [Complex.ofReal_injective (mul_right_cancel₀ hi he)]

theorem tangent_lie : D.tangent ∈ C.g := by
  suffices C.B.compl₁₂ D.tangent LinearMap.id + C.B.compl₁₂ LinearMap.id D.tangent = 0 from by
    intro x y
    exact DFunLike.congr_fun (DFunLike.congr_fun this x) y
  apply D.b.ext
  intro i
  apply D.b.ext
  intro j
  change C.B (D.tangent (D.b i)) (D.b j) + C.B (D.b i) (D.tangent (D.b j)) = 0
  have he := a.property.1 (D.b i) (D.b j)
  rw [D.eigen,D.eigen] at he
  simp only [tangent_basis,map_smul,LinearMap.smul_apply,smul_eq_mul,← mul_assoc] at he ⊢
  by_cases h : C.B (D.b i) (D.b j) = 0
  · simp only [h,mul_zero,add_zero]
  have hid : D.d j * D.d i = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, Complex.ofReal_one]
    exact mul_right_cancel₀ h (he.trans (one_mul _).symm)
  rw [← add_mul,← Complex.ofReal_add,add_comm,← log_mul (D.pos j).ne' (D.pos i).ne',
    hid,log_one,Complex.ofReal_zero,zero_mul]

theorem tangent_mem (ha : C.inverter * a * C.inverter⁻¹ = a⁻¹) : D.tangent ∈ C.p := by
  refine ⟨D.tangent_lie,?_⟩
  suffices C.S.comp D.tangent = -(D.tangent.comp C.S) from DFunLike.congr_fun this
  rw [mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq] at ha
  apply D.b.ext
  intro i
  have hi : a.val (C.L (D.b i)) = (((D.d i)⁻¹ : ℝ) : ℂ) • C.L (D.b i) := by
    have he := congrArg (fun u : C.realGroup ↦ u.val (D.b i)) ha
    change a.val (C.L (a.val (D.b i))) = C.L (D.b i) at he
    rw [D.eigen, map_smul, map_smul] at he
    rw [Complex.ofReal_inv]
    exact (eq_inv_smul_iff₀ (by exact_mod_cast (D.pos i).ne')).mpr he
  change C.S (D.tangent (D.b i)) = -D.tangent (C.S (D.b i))
  rw [C.S_apply,C.S_apply,tangent_basis,map_smul,map_smul,D.tangent_eigen _ _ hi,
    log_inv,Complex.ofReal_neg,neg_smul,smul_neg,neg_neg]

theorem power_add (s t : ℝ) : D.power (s+t) = D.power s * D.power t :=
  Subtype.ext (LinearEquiv.toLinearMap_injective (D.scale_add s t))

theorem power_one : D.power 1 = a := by rw [← add_halves (1:ℝ),power_add,power_square]

theorem power_tangent (L : Module.Dual ℂ (End ℂ V)) :
    HasDerivAt (fun t ↦ L (D.power t).val.toLinearMap) (L D.tangent) 0 := by
  classical
  let R (i) := (D.b.coord i).smulRight (D.b i)
  have e (t : ℝ) : (D.power t).val.toLinearMap =
      ∑ i, ((D.d i ^ t : ℝ) : ℂ) • R i := by
    apply D.b.ext
    intro j
    change D.scale t (D.b j) = _
    simp [scale_basis,R,Basis.coord_apply,Finsupp.single_apply,ite_smul]
  have h : D.tangent = ∑ i, (log (D.d i) : ℂ) • R i := by
    apply D.b.ext
    intro j
    simp [tangent_basis,R,Basis.coord_apply,Finsupp.single_apply,ite_smul]
  simp only [e,h,map_sum,map_smul,smul_eq_mul]
  refine HasDerivAt.fun_sum (fun i _ ↦ ?_)
  simp only [Real.rpow_def_of_pos (D.pos i)]
  simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (log (D.d i))).exp.ofReal_comp).mul_const (L (R i))

end BMSZ.ClassicalSpace.PositiveDiagonal
