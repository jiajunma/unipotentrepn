import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.SignedTerms

/-! # The two layer sums agree by summing a constant and rearranging multiplication -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

open BMSZ BMSZ.Orbit ClassicalSpace Levi MvPolynomial
open ClassicalSpace.PolarOrbit SYD BMSZ.Analysis

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {C : ClassicalSpace V} {T : Module.End ℂ V} {k : ℕ}
    {s : Kind} {E : SYD} {D : ILS} {c p : Signs}
    {J Λ : Type} [Fintype J] [Fintype Λ] {m : SYD.Cycle}
    {X R : Type} [AddCommGroup X] [Module ℂ X] [Fintype R]
open BMSZ.Analysis.SectionTen.Moment (Poly Fibre)
variable (N : R → Type) [∀ j, AddCommGroup (N j)] [∀ j, Module ℂ (N j)]
    [∀ j, Module (Poly X) (N j)] [∀ j, IsScalarTower ℂ (Poly X) (N j)] (x : Module.End ℂ X)

/-- The two layer sums agree by summing a constant and rearranging multiplication. -/
theorem signed_layer_total :
    (∑ j : R, ∑ _i : Λ, finrank ℂ (Fibre (N j) x)) =
      (∑ j : R, finrank ℂ (Fibre (N j) x)) * Fintype.card Λ := by
  simp_rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [← Finset.mul_sum]
  exact Nat.mul_comm _ _

end BMSZ.Theory.LeviExtension.Effective
