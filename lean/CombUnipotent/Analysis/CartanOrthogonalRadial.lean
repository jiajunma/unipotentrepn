import CombUnipotent.Analysis.CartanOrthogonalWeights

/-! # The split coordinates already have unit norm -/

noncomputable section
namespace BMSZ.Analysis.Polar.Lie
open ClassicalSpace RootDensity
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V}

variable {R : Signature} {H : Seed C R} {χ : Coord R.rank → ℝ}
  {A : Module.End ℂ V}



open LinearMap Finset

theorem axes_mass (R : Signature) (t u : Coord R.rank) :
    ∑ i : Slots R, Weights.axis t i * Weights.axis u i = mass R * ∑ i, t i * u i := by
  simp [Slots,Fintype.sum_sum_type,Fintype.sum_prod_type,Weights.axis,Weights.pm,
    mass,← Finset.mul_sum,← two_mul]
  ring

theorem hs_gen (H : Seed C R) (t u : Coord R.rank) :
    hs C R (gen H t) (gen H u) = ∑ i, t i * u i := by
  rw [hs_apply,gen_theta,neg_mul,map_neg,Complex.neg_re,neg_neg,trace_eq_matrix_trace ℂ H.D.b,
    Matrix.trace,Complex.re_sum,div_eq_iff (mass_pos R).ne',mul_comm,← axes_mass]
  refine Eq.trans ?_ (Equiv.sum_comp H.spectrum.enum (fun i ↦ Weights.axis t i * Weights.axis u i))
  apply sum_congr rfl
  intro i _
  simp [Matrix.diag_apply,LinearMap.toMatrix_apply,mul_apply_eq_comp,gen_basis,exponent,-Complex.coe_smul,mul_comm]

theorem hs_single (H : Seed C R) (i j : Fin R.rank) :
    hs C R (gen H (Pi.single i 1)) (gen H (Pi.single j 1)) = if i = j then 1 else 0 := by
  rw [hs_gen]
  simp [Pi.single_apply,eq_comm]

end BMSZ.Analysis.Polar.Lie
