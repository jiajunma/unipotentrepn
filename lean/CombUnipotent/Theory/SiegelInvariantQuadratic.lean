import CombUnipotent.Theory.SiegelInvariantTensor

/-! # Invariance of the quadratic expression in the skew generators -/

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

variable {M : Type} [AddCommGroup M] [Module ℂ M] (A : Calculus Q M)

def skew_map (Q : Form ι b) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ := LinearMap.id - Q.sharp

theorem root (Q : Form ι b) (i j : ι) :
    skew_map Q (SiegelGenerator.unit i j) = Q.root i j := rfl

include h in
theorem conjugate (X) : skew_map Q (ad Y X) = ad Y (skew_map Q X) := by
  change ad Y X - Q.sharp (ad Y X) = ad Y (X - Q.sharp X)
  rw [sharp h,map_sub]

def product : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ →ₗ[ℂ] End ℂ M :=
  LinearMap.mk₂ ℂ (fun X Z ↦ A.D (skew_map Q X) * A.D (skew_map Q Z))
    (fun X Y Z ↦ by rw [map_add,map_add,add_mul])
    (fun c X Z ↦ by rw [map_smul,map_smul,smul_mul_assoc])
    (fun X Y Z ↦ by rw [map_add,map_add,mul_add])
    (fun c X Z ↦ by rw [map_smul,map_smul,mul_smul_comm])

theorem product_apply (X Z) : product A X Z = A.D (skew_map Q X) * A.D (skew_map Q Z) := rfl

include h in
theorem total : (∑ i, ∑ j, A.D (ad Y (Q.root i j)) * A.D (ad Y (Q.root j i))) = A.total := by
  simpa only [product_apply,conjugate h,root,Calculus.total] using invariant h (product A)

end BMSZ.Theory.SiegelInvariant
