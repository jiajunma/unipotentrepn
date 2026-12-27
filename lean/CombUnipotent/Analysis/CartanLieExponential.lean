import CombUnipotent.Analysis.CartanTangentFormula

/-! # Algebraic identities for the exponential on a classical space -/

noncomputable section
namespace BMSZ.Analysis.Polar.Lie
open NormedSpace Filter

section Sum

variable {B D : Type*} [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  [NormedRing D] [NormedAlgebra ℝ D] [FiniteDimensional ℝ D]
  {U : Type*} [AddCommGroup U] [Module ℝ U]

/-- Passing an equality of powers to exponentials, including when
the common target carries no topology. -/
theorem exp_compare (f : B →ₗ[ℝ] U) (g : D →ₗ[ℝ] U) (x : B) (y : D)
    (h : ∀ n : ℕ, f (x^n) = g (y^n)) : f (exp x) = g (exp y) := by
  let S := LinearMap.ker (f.comp (LinearMap.fst ℝ B D) - g.comp (LinearMap.snd ℝ B D))
  have he (a : B × D) : a ∈ S ↔ f a.1 = g a.2 := by
    unfold S
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
    rfl
  have hx := expSeries_hasSum_exp (𝕂 := ℝ) x
  have hy := expSeries_hasSum_exp (𝕂 := ℝ) y
  apply (he (exp x,exp y)).mp
  apply S.isClosed_of_finiteDimensional.mem_of_tendsto (hx.prodMk hy)
  refine Eventually.of_forall fun s ↦ S.sum_mem fun n _ ↦ ?_
  rw [he]
  simp only [expSeries_apply_eq,map_smul,h]

end Sum

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  (E : Module.End ℂ V ≃ₐ[ℝ] B)

def ex (A : Module.End ℂ V) : Module.End ℂ V := E.symm (exp (E A))

omit [FiniteDimensional ℝ B] in
theorem ex_map (A : Module.End ℂ V) : E (ex E A) = exp (E A) := E.apply_symm_apply _

theorem ex_inv (A : Module.End ℂ V) : ex E A * ex E (-A) = 1 := by
  apply E.injective
  rw [map_mul,ex_map,ex_map,map_neg,Tangent.exp_inv,map_one]

theorem compare {U : Type*} [AddCommGroup U] [Module ℝ U]
    (f g : Module.End ℂ V →ₗ[ℝ] U) (X Y : Module.End ℂ V)
    (h : ∀ n : ℕ, f (X^n) = g (Y^n)) : f (ex E X) = g (ex E Y) := by
  refine exp_compare (f.comp E.symm.toLinearMap) (g.comp E.symm.toLinearMap) (E X) (E Y) ?_
  intro n
  simpa using h n

def ev (x : V) : Module.End ℂ V →ₗ[ℝ] V := (LinearMap.applyₗ x).restrictScalars ℝ

theorem ev_apply (x : V) (A : Module.End ℂ V) : ev x A = A x := rfl

theorem ex_scalar (A : Module.End ℂ V) (x : V) (t : ℝ) (h : A x = (t:ℂ) • x) :
    ex E A x = (Real.exp t : ℂ) • x := by
  have he (r : ℝ) : r • x = (r:ℂ) • x := (IsScalarTower.algebraMap_smul ℂ r x).symm
  rw [← he,Real.exp_eq_exp_ℝ]
  refine exp_compare ((ev x).comp E.symm.toLinearMap) ((LinearMap.lsmul ℝ V).flip x) (E A) t ?_
  intro n
  change E.symm (E A ^ n) x = (t^n) • x
  rw [← map_pow,E.symm_apply_apply,he]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,map_smul,h,smul_smul,pow_succ,
      Complex.ofReal_mul]

end BMSZ.Analysis.Polar.Lie
