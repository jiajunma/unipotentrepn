import CombUnipotent.Analytic.MatrixGeneration
import CombUnipotent.Analytic.MatrixPhases

/-! # Relative phases and automorphisms of scalar units -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
open scoped Matrix.Norms.Operator

theorem matrix_phase_difference (a b : ℂ) :
    Complex.exp (π * Complex.I * a) = Complex.exp (π * Complex.I * b) ↔ ∃ k : ℤ, a - b = 2 * (k : ℂ) := by
  rw [Complex.exp_eq_exp_iff_exp_sub_eq_one, ← mul_sub, exp_pi_I_iff]

theorem matrix_center_automorphism {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : (Matrix ι ι ℂ)ˣ ≃* (Matrix ι ι ℂ)ˣ) {u : (Matrix ι ι ℂ)ˣ}
    (hc : u ∈ Subgroup.center ((Matrix ι ι ℂ)ˣ)) (hu : u ^ 2 = 1) :
    σ u ∈ Subgroup.center ((Matrix ι ι ℂ)ˣ) ∧ σ u ^ 2 = 1 := by
  constructor
  · rw [Subgroup.mem_center_iff]
    intro g
    obtain ⟨v, hv⟩ := σ.surjective g
    rw [← hv]
    simpa only [map_mul] using
      congrArg (fun x => σ x) ((Subgroup.mem_center_iff.mp hc) v)
  · rw [← map_pow, hu, map_one]

end BMSZ.Counting.Analytic
