import CombUnipotent.Theory.SiegelHighestVector

/-! # Right differentiation of holomorphic matrix functions -/

noncomputable section

namespace BMSZ.Theory.SiegelJet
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
open SiegelCasimir
variable {m n : ℕ} {b : Bool} {x : Fin n → ℕ} {i j : Fin m}

variable {Q : Form (Fin m) b}

open scoped Matrix.Norms.Operator
open SiegelHighest
abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℂ
variable {P : Mat m → ℂ} {Z X Y : Mat m}

theorem matrix {p : ℝ → Mat m} (h : Tangent p X) : HasDerivAt p X 0 := by
  have ht : HasDerivAt (fun t i j ↦ p t i j) (fun i j ↦ X i j) 0 :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr (h i)
  let f : (Fin m → Fin m → ℂ) →ₗ[ℝ] Mat m := (Matrix.ofLinearEquiv ℝ).toLinearMap
  exact f.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 ht

def right (X : Mat m) (P : Mat m → ℂ) (Z : Mat m) : ℂ :=
  fderiv ℂ P Z (Z * X)

theorem smooth (X : Mat m) (h : ContDiff ℂ ∞ P) : ContDiff ℂ ∞ (right X P) := by
  exact (h.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_id.mul contDiff_const)

theorem second (X Y Z : Mat m) (h : ContDiff ℂ ∞ P) :
    right X (right Y P) Z =
      fderiv ℂ P Z (Z * X * Y) + fderiv ℂ (fderiv ℂ P) Z (Z * X) (Z * Y) := by
  let l := (LinearMap.mulRight ℂ Y).toContinuousLinearMap
  have hd := ((h.fderiv_right (m := ∞) (by simp)).differentiable (by simp) Z).hasFDerivAt
  exact DFunLike.congr_fun (hd.clm_apply l.hasFDerivAt).fderiv (Z * X)

theorem lie (X Y Z : Mat m) (h : ContDiff ℂ ∞ P) :
    right X (right Y P) Z - right Y (right X P) Z = right (comm X Y) P Z := by
  have hs : IsSymmSndFDerivAt ℂ P Z := h.contDiffAt.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]; norm_num)
  rw [second X Y Z h,second Y X Z h]
  erw [hs.eq (Z * X) (Z * Y),add_sub_add_right_eq_sub]
  rw [right,SiegelHighest.comm,mul_sub,map_sub,mul_assoc,mul_assoc]

end BMSZ.Theory.SiegelJet
