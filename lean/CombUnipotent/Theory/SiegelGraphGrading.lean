import CombUnipotent.Theory.SiegelGraphNoncompact

/-! # The opposite graph under the actual grading involution -/

noncomputable section

namespace BMSZ.Theory.SiegelGraph
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap
open SiegelGenerator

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

open SiegelLength

namespace Model
variable {G : Chart S Q n} (B : Model G)

open SiegelComponent

def Graded : Prop :=
  (∀ v, B.top (R.space.L v) = B.top v) ∧
    ∀ v, B.bottom (R.space.L v) = - B.bottom v

theorem opposite (hg : B.Graded) (c : R.CoverData) (hd : R.space.d = 1) (a : R.native.K) :
    G.Z (a * grading R) = -G.Z a := by
  have he : ((a * grading R).val)⁻¹ = (grading R).val * a.val⁻¹ := by
    have hi : (grading R)⁻¹ = grading R := inv_eq_of_mul_eq_one_right (square c hd)
    rw [Subgroup.coe_mul,mul_inv_rev]
    exact congrArg (· * a.val⁻¹) (congrArg Subtype.val hi)
  have ht (v) : (rep R (a * grading R).val⁻¹).val v =
      R.space.L ((rep R a.val⁻¹).val v) := by
    rw [he,map_mul,represented]
    rfl
  have hu : B.block B.top (a*grading R).val = B.block B.top a.val := by
    ext r j
    rw [B.toFrame.entry,B.toFrame.entry,ht,hg.1]
  have hv : B.block B.bottom (a*grading R).val = - B.block B.bottom a.val := by
    ext r j
    rw [B.toFrame.entry,Matrix.neg_apply,B.toFrame.entry,ht,hg.2]
    rfl
  have h := B.graph (a*grading R)
  rw [hv,hu,B.graph,mul_neg] at h
  have hx := congrArg (· * (B.block B.bottom a.val)⁻¹) h
  simp only [neg_mul,mul_assoc,Matrix.mul_nonsing_inv _ (B.invertible a),mul_one] at hx
  exact neg_eq_iff_eq_neg.mp hx.symm

end Model

end BMSZ.Theory.SiegelGraph
