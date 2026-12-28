import CombUnipotent.Theory.SiegelRotationLift

/-! # The lower compact block acts by right translation of the graph -/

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

theorem upper (a : R.native.K) :
    E.frame.block E.frame.top (a * compact E h).val = E.frame.block E.frame.top a.val := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [E.block,E.block,Subgroup.coe_mul,mul_inv_rev,map_mul]
  change E.frame.top ((rep R _).val ((rep R _).val _)) = _
  rw [inverse,up]

theorem lower (a : R.native.K) :
    E.frame.block E.frame.bottom (a * compact E h).val =
      Yᴴ * E.frame.block E.frame.bottom a.val := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec,E.block,E.block,Subgroup.coe_mul,mul_inv_rev,map_mul]
  change E.frame.bottom ((rep R _).val ((rep R _).val _)) = _
  rw [inverse,down]

theorem translate (a : R.native.K) : E.Z (a * compact E h) = E.Z a * Y := by
  rw [SiegelWitt.Basis.Z,SiegelWitt.Basis.Z,upper,lower,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,mul_assoc]

theorem base : E.Z 1 = 1 := by
  have h₁ : E.frame.block E.frame.top (1 : R.native.K).val = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [E.block,Matrix.one_mulVec,Subgroup.coe_one,inv_one,map_one]
    exact E.top_e _
  have h₂ : E.frame.block E.frame.bottom (1 : R.native.K).val = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [E.block,Matrix.one_mulVec,Subgroup.coe_one,inv_one,map_one]
    exact E.bottom_e _
  rw [SiegelWitt.Basis.Z,h₁,h₂,Matrix.conjTranspose_one,one_mul]

theorem image : E.Z (compact E h) = Y := by
  simpa only [one_mul,base] using translate E h 1

theorem coset (a c : R.native.K) :
    E.Z (a * compact E ((E.real a).adjoint.mul (E.real c))) = E.Z c := by
  rw [translate,← mul_assoc,mul_eq_one_comm.mp (E.real a).unitary,one_mul]

end BMSZ.Theory.SiegelRotation
