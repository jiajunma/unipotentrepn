import CombUnipotent.Theory.SiegelRotationSplit

/-! # A compact representative of every isometry of the weight coordinates -/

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

variable {Y : Matrix ι ι ℂ} (h : Isometry Q Y)

include h in
theorem preserves (v w) :
    R.space.B (block E Y v) (block E Y w) = R.space.B v w := by
  rw [E.bilinear,E.bilinear,up,up,down,down,SiegelBlock.bilinear,h.compatible,
    Matrix.mulVec_mulVec _ Yᴴ Y,h.unitary,Matrix.one_mulVec]

include h in
theorem commutes (v) : R.space.J (block E Y v) = block E Y (R.space.J v) := by
  apply sub_eq_zero.mp
  apply SiegelBlock.separates
  intro x
  obtain ⟨w,rfl⟩ := (equiv E h).surjective x
  change R.space.B (block E Y w) _ = _
  rw [map_sub,sub_eq_zero,preserves E h,E.hermitian,E.hermitian,up,up,down,down,
    SiegelBlock.hermitian,Matrix.mulVec_mulVec,h.unitary,Matrix.one_mulVec]

theorem graded (Y : Matrix ι ι ℂ) (v) :
    R.space.L (block E Y v) = block E Y (R.space.L v) := by
  apply ext E
  · rw [E.upper,up,up,E.upper]
  rw [E.lower,down,down,E.lower,Matrix.mulVec_neg]

def element : R.space.realGroup :=
  ⟨equiv E h,preserves E h,commutes E h⟩

def compact : R.native.K := by
  refine ⟨SiegelSeed.lift (element E h),?_⟩
  change (rep R _).val ∈ R.space.compactGroup
  rw [projects]
  exact ⟨(element E h).prop,graded E Y⟩

theorem represented : rep R (compact E h).val = element E h := projects _

theorem value (v) : (rep R (compact E h).val).val v = block E Y v := by
  rw [represented]
  rfl

theorem inverse (v) : (rep R (compact E h).val⁻¹).val v = block E Yᴴ v := by
  rw [map_inv,represented]
  rfl

end BMSZ.Theory.SiegelRotation
