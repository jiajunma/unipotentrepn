import CombUnipotent.Theory.SiegelRotationFibers

/-! # Affine extension of lower compact matrices in the actual real coordinates -/

noncomputable section

namespace BMSZ.Theory.SiegelRotation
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

open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Bool}
open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {R : ClassicalGroup} {L : Sections R}
  {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {i : Cases s xs} {u : F.Coordinates i}
  {ψ : u.frame.native.large →* ℂ} {S : ScalarSection u ψ L}
  {Q : Form ι b} {n : ℕ}

variable (E : SiegelWitt.Basis u Q)

open GoodIntegral.Directional Filter Topology ContDiff

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  (e : R.V ≃ₗ[ℝ] Y)

def linear (Z : Matrix ι ι ℂ) : End ℂ R.V := (split E).symm.toLinearMap.comp
  ((0 : R.V →ₗ[ℂ] (ι → ℂ)).prod (Z.mulVecLin.comp E.frame.bottom))

theorem first (Z : Matrix ι ι ℂ) (v : R.V) :
    E.frame.top (linear E Z v) = 0 :=
  congrArg Prod.fst ((split E).apply_symm_apply (0,Z *ᵥ E.frame.bottom v))

theorem second (Z : Matrix ι ι ℂ) (v : R.V) :
    E.frame.bottom (linear E Z v) = Z *ᵥ E.frame.bottom v :=
  congrArg Prod.snd ((split E).apply_symm_apply (0,Z *ᵥ E.frame.bottom v))

def matrices : (ι → ι → ℂ) →ₗ[ℂ] End ℂ R.V where
  toFun z := linear E (Matrix.of z)
  map_add' z w := by
    apply LinearMap.ext
    intro v
    rw [LinearMap.add_apply]
    apply ext E
    · rw [map_add E.frame.top,first,first,first,add_zero]
    rw [map_add E.frame.bottom,second,second,second]
    exact Matrix.add_mulVec (Matrix.of z) (Matrix.of w) _
  map_smul' c z := by
    apply LinearMap.ext
    intro v
    rw [LinearMap.smul_apply,RingHom.id_apply]
    apply ext E
    · rw [map_smul E.frame.top,first,first,smul_zero]
    rw [map_smul E.frame.bottom,second,second]
    exact Matrix.smul_mulVec c (Matrix.of z) _

def ambient : End ℂ R.V →ₗ[ℝ] (Y →L[ℝ] Y) where
  toFun T := LinearMap.toContinuousLinearMap
    (e.toLinearMap.comp ((T.restrictScalars ℝ).comp e.symm.toLinearMap))
  map_add' T U := by
    apply ContinuousLinearMap.ext
    intro y
    exact map_add e _ _
  map_smul' c T := by
    apply ContinuousLinearMap.ext
    intro y
    exact map_smul e _ _

def affine (z : ι → ι → ℂ) : Y →L[ℝ] Y :=
  ambient e (block E 0) + ambient e (matrices E z)

theorem smooth : ContDiff ℝ ∞ (affine E e) :=
  contDiff_const.add (LinearMap.toContinuousLinearMap
    ((ambient e).comp ((matrices E).restrictScalars ℝ))).contDiff

theorem actual (Z : Matrix ι ι ℂ) : affine E e (matrix Z) = ambient e (block E Z) := by
  rw [affine,← map_add]
  apply congrArg (ambient e)
  apply LinearMap.ext
  intro v
  change block E 0 v + linear E Z v = _
  apply ext E
  · rw [map_add,up,up,first,add_zero]
  rw [map_add,down,down,second,Matrix.zero_mulVec,zero_add]

theorem identity : affine E e (matrix 1) = 1 := by
  rw [actual]
  apply ContinuousLinearMap.ext
  intro y
  change e (block E 1 (e.symm y)) = y
  rw [unit,e.apply_symm_apply]

end BMSZ.Theory.SiegelRotation
