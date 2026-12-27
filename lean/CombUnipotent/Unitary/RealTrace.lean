import CombUnipotent.Unitary.HomCoordinates

/-! # The real trace and the Heisenberg central coordinate in §12.2 -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {Q : Hermitian V} {R : Hermitian W} {T : Module.End ℂ V} {N : Module.End ℂ W}

namespace HomModel
open scoped TensorProduct
open Moment

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem real_rank_one (l : V →ₗ[ℂ] ℂ) (x : V) :
    trace ℝ V ((l.smulRight x).restrictScalars ℝ) = 2 * (l x).re := by
  let u := Complex.reLm.comp (l.restrictScalars ℝ)
  let v := Complex.imLm.comp (l.restrictScalars ℝ)
  have he : (l.smulRight x).restrictScalars ℝ =
      u.smulRight x + v.smulRight (Complex.I • x) := by
    ext y
    change l y • x = (l y).re • x + (l y).im • (Complex.I • x)
    rw [← Complex.coe_smul,← Complex.coe_smul,smul_smul,← add_smul,Complex.re_add_im]
  rw [he,map_add,trace_smulRight,trace_smulRight]
  change _ + (l (Complex.I • x)).im = _
  rw [map_smul,smul_eq_mul,Complex.I_mul_im,two_mul]
  rfl

theorem real_trace (L : Module.End ℂ V) :
    trace ℝ V (L.restrictScalars ℝ) = 2 * (trace ℂ V L).re := by
  let b := Module.finBasis ℂ V
  have he : L = ∑ i, (b.coord i).smulRight (L (b i)) := by
    ext y
    conv_lhs => rw [← b.sum_repr y,map_sum]
    simp [LinearMap.sum_apply]
  let r := LinearMap.restrictScalarsₗ ℝ ℂ V V ℂ
  change trace ℝ V (r L) = 2 * Complex.reLm (trace ℂ V L)
  rw [he,map_sum,map_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [trace_smulRight]
  exact real_rank_one (b.coord i) (L (b i))

theorem symplectic (Q : Hermitian V) (R : Hermitian W) (b : RealBasis R)
    (z t : V ⊗[ℂ] W) :
    trace ℝ W (((adj Q R b z).comp (arrow R b t)).restrictScalars ℝ) =
      2 * ((product Q R).B z t).im := by
  have he := trace_left Q R LinearMap.id t z
  rw [TensorProduct.map_id,LinearMap.id_apply,LinearMap.id_comp] at he
  rw [real_trace,trace_comp_comm',composite,map_smul,← he,← (product Q R).herm,
      smul_eq_mul,Complex.I_mul_re,Complex.conj_im,neg_neg]

end HomModel

end BMSZ.TypeA.Induction
