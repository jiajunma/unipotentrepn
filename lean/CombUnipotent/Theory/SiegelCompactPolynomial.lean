import CombUnipotent.Theory.SiegelRotationRows

/-! # Graph matrix coefficients are polynomials in the defining real coordinates -/

noncomputable section

namespace BMSZ.Theory.SiegelCompact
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

def read (T : R.V →ₗ[ℂ] (ι → ℂ)) (D : Y →L[ℝ] Y) (k j : ι) :=
  T (e.symm (D (e (E.e (Pi.single j 1)).val))) k

theorem read_smooth (T : R.V →ₗ[ℂ] (ι → ℂ)) (k j : ι) :
    ContDiff ℝ ∞ (fun D ↦ read E e T D k j) := by
  let p : Y →ₗ[ℝ] ℂ := (((LinearMap.proj k).comp T).restrictScalars ℝ).comp e.symm.toLinearMap
  exact (LinearMap.toContinuousLinearMap p).contDiff.comp
    (contDiff_id.clm_apply (contDiff_const (c := e (E.e (Pi.single j 1)).val)))

def polynomial (D : Y →L[ℝ] Y) : ι → ι → ℂ :=
  fun k j ↦ ∑ l, read E e E.frame.top D k l * conj (read E e E.frame.bottom D j l)

theorem polynomial_smooth : ContDiff ℝ ∞ (polynomial E e) :=
  contDiff_pi.mpr fun k ↦ contDiff_pi.mpr fun j ↦
    ContDiff.sum fun l _ ↦ (read_smooth E e E.frame.top k l).mul
      (Complex.conjCLE.contDiff.comp (read_smooth E e E.frame.bottom j l))

theorem polynomial_value (a : R.native.K) :
    polynomial E e (native e a⁻¹) = matrix (E.Z a) := by
  have hr (T : R.V →ₗ[ℂ] (ι → ℂ)) (k j : ι) :
      read E e T (native e a⁻¹) k j = E.frame.block T a.val k j := by
    rw [E.frame.entry]
    change T (e.symm (NativeCoordinates.matrix e a.val⁻¹ (e (E.e (Pi.single j 1)).val))) k = _
    erw [NativeCoordinates.matrix_apply,e.symm_apply_apply]
    rfl
  funext k j
  simp only [polynomial,hr,SiegelGraph.matrix,SiegelWitt.Basis.Z,Matrix.mul_apply,Matrix.conjTranspose_apply]
  rfl

def trace (Q : Form ι b) (T : Matrix ι ι ℂ) : (ι → ι → ℂ) →ₗ[ℂ] ℂ :=
  (Matrix.traceLinearMap ι ℂ ℂ).comp <| (LinearMap.mulRight ℂ T).comp <|
    Q.sharp.comp (Matrix.ofLinearEquiv ℂ).toLinearMap

def multiplier (T : Matrix ι ι ℂ) (D : Y →L[ℝ] Y) : ℂ :=
  trace Q T (polynomial E e D)

theorem smooth (T) : ContDiff ℝ ∞ (multiplier E e T) :=
  (LinearMap.toContinuousLinearMap ((trace Q T).restrictScalars ℝ)).contDiff.comp
    (polynomial_smooth E e)

theorem value (T) (a : R.native.K) :
    multiplier E e T (native e a⁻¹) = Q.coordinate (E.Z a) T := by
  rw [multiplier,polynomial_value]
  rfl

end BMSZ.Theory.SiegelCompact
