import CombUnipotent.Theory.SiegelInvariantAction

/-! # A finite trace tensor identity with values in an arbitrary module -/

noncomputable section

namespace BMSZ.Theory.SiegelInvariant
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap
open SiegelGenerator
open SiegelGraph
open SiegelBlock
open SiegelLength
open SiegelWitt
open SiegelRotation
open GoodIntegral.Directional Filter Topology
open scoped ContDiff
open SiegelMinor
open SiegelTranslate

open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Bool}
variable {Q : Form ι b} {Y : Matrix ι ι ℂ} (h : Isometry Q Y)

variable {M : Type} [AddCommGroup M] [Module ℂ M]

omit [DecidableEq ι] [Module ℂ M] in
theorem exchange (f : ι → ι → ι → ι → M) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  have he (i) : (∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ j, f i j k l := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  simp_rw [he]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

variable (B : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ →ₗ[ℂ] M)

theorem expand (X Z) :
    B X Z = ∑ k, ∑ l, B (SiegelGenerator.unit k l)
      ((SiegelGenerator.unit l k * X).trace • Z) := by
  have he := congrArg (fun T ↦ B T Z) (SiegelGenerator.dual X)
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply] at he
  rw [Finset.sum_comm]
  simpa only [Matrix.trace_mul_comm X,map_smul] using he.symm

include h in
theorem invariant :
    (∑ i, ∑ j, B (ad Y (SiegelGenerator.unit i j)) (ad Y (SiegelGenerator.unit j i))) =
    ∑ i, ∑ j, B (SiegelGenerator.unit i j) (SiegelGenerator.unit j i) := by
  calc
    _ = ∑ i, ∑ j, ∑ k, ∑ l, B (SiegelGenerator.unit k l)
        ((SiegelGenerator.unit l k * ad Y (SiegelGenerator.unit i j)).trace •
          ad Y (SiegelGenerator.unit j i)) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ expand B _ _
    _ = _ := by
      rw [exchange]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [← map_sum,dual h]

end BMSZ.Theory.SiegelInvariant
