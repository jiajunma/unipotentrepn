import CombUnipotent.Theory.SiegelRotationAffine

/-! # Reading neighborhoods via the compact defining matrices -/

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

abbrev native : R.native.K →* (Y →L[ℝ] Y) :=
  (NativeCoordinates.action (S := R) e).comp R.native.K.subtype

theorem lift_matrix {Z : Matrix ι ι ℂ} (h : Isometry Q Z) :
    native e (compact E h) = affine E e (matrix Z) := by
  rw [actual]
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := e.surjective x
  change NativeCoordinates.matrix e (compact E h).val (e v) = e (block E Z (e.symm (e v)))
  rw [NativeCoordinates.matrix_apply,e.symm_apply_apply]
  exact congrArg e (value E h v)

variable (r : R.CoverData) (hc : Continuous (native e))
include r hc E

theorem embedding : IsClosedEmbedding (native e) := by
  apply hc.isClosedEmbedding
  intro a d he
  apply Subtype.ext
  apply r.standard.faithful (SiegelComponent.linear E.hd)
  change rep R a.val = rep R d.val
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  have h := congrArg (fun T : Y →L[ℝ] Y ↦ T (e v)) he
  change NativeCoordinates.matrix e a.val (e v) = NativeCoordinates.matrix e d.val (e v) at h
  rw [NativeCoordinates.matrix_apply,NativeCoordinates.matrix_apply] at h
  exact e.injective h

theorem near {p : R.native.K → Prop} (hk : ∀ᶠ k in 𝓝 1, p k) :
    ∀ᶠ Z in 𝓝 (1 : Y →L[ℝ] Y), ∀ k, native e k = Z → p k := by
  rw [(embedding E e r hc).isEmbedding.isInducing.nhds_eq_comap,map_one] at hk
  obtain ⟨t,ht,hs⟩ := hk
  filter_upwards [ht] with z hz k he
  exact hs (show k ∈ native e ⁻¹' t by rw [Set.mem_preimage,he]; exact hz)

def shift (Z : Matrix ι ι ℂ) : (ι → ι → ℂ) →ₗ[ℂ] (ι → ι → ℂ) :=
  (Matrix.ofLinearEquiv ℂ).symm.toLinearMap.comp
    ((LinearMap.mulLeft ℂ Z).comp (Matrix.ofLinearEquiv ℂ).toLinearMap)

omit r hc E in
theorem shift_smooth (Z : Matrix ι ι ℂ) : ContDiff ℝ ∞ (shift Z) :=
  (LinearMap.toContinuousLinearMap ((shift Z).restrictScalars ℝ)).contDiff

omit r hc in
theorem at_base (a : R.native.K) :
    affine E e (shift (E.Z a)ᴴ (matrix (E.Z a))) = 1 := by
  change affine E e (matrix ((E.Z a)ᴴ * E.Z a)) = 1
  rw [(E.real a).unitary,identity]

end BMSZ.Theory.SiegelRotation
