import CombUnipotent.Theory.SiegelTranslateRange

/-! # All pairs of compact matrix isometries occur -/

noncomputable section

namespace BMSZ.Theory.SiegelTranslate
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

variable (Y Z : Matrix ι ι ℂ) (hu : Isometry Q Y) (hv : Isometry Q Z)

def pair : End ℂ R.V := (SiegelRotation.split E).symm.toLinearMap.comp
  ((Y.mulVecLin.comp E.frame.top).prod (Z.mulVecLin.comp E.frame.bottom))

theorem left (v) : E.frame.top (pair E Y Z v) = Y *ᵥ E.frame.top v :=
  congrArg Prod.fst ((SiegelRotation.split E).apply_symm_apply
    (Y *ᵥ E.frame.top v,Z *ᵥ E.frame.bottom v))

theorem right (v) : E.frame.bottom (pair E Y Z v) = Z *ᵥ E.frame.bottom v :=
  congrArg Prod.snd ((SiegelRotation.split E).apply_symm_apply
    (Y *ᵥ E.frame.top v,Z *ᵥ E.frame.bottom v))

include hu hv in
theorem left_inv (v) : pair E Yᴴ Zᴴ (pair E Y Z v) = v := by
  apply SiegelRotation.ext E
  · rw [left,left,Matrix.mulVec_mulVec,hu.unitary,Matrix.one_mulVec]
  rw [right,right,Matrix.mulVec_mulVec,hv.unitary,Matrix.one_mulVec]

def linear : R.V ≃ₗ[ℂ] R.V where
  toLinearMap := pair E Y Z
  invFun := pair E Yᴴ Zᴴ
  left_inv := left_inv E Y Z hu hv
  right_inv v := by
    have he := left_inv E _ _ hu.adjoint hv.adjoint v
    rw [Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_conjTranspose] at he
    exact he

include hu hv in
theorem invariant (v w) :
    R.space.B (pair E Y Z v) (pair E Y Z w) = R.space.B v w := by
  rw [E.bilinear,E.bilinear,left,left,right,right,SiegelBlock.bilinear,
    SiegelBlock.bilinear,hu.compatible,hv.compatible,
    Matrix.mulVec_mulVec _ Yᴴ Y,Matrix.mulVec_mulVec _ Zᴴ Z,hu.unitary,hv.unitary,
    Matrix.one_mulVec,Matrix.one_mulVec]

include hu hv in
theorem real (v) : R.space.J (pair E Y Z v) = pair E Y Z (R.space.J v) := by
  apply sub_eq_zero.mp
  apply SiegelBlock.separates
  intro w
  obtain ⟨x,rfl⟩ := (linear E Y Z hu hv).surjective w
  change R.space.B (pair E Y Z x) _ = _
  rw [map_sub,sub_eq_zero,invariant E Y Z hu hv,E.hermitian,E.hermitian,left,left,right,right,
    SiegelBlock.hermitian,SiegelBlock.hermitian,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
    hu.unitary,hv.unitary,Matrix.one_mulVec,Matrix.one_mulVec]

theorem graded (v) : R.space.L (pair E Y Z v) = pair E Y Z (R.space.L v) := by
  apply SiegelRotation.ext E
  · rw [E.upper,left,left,E.upper]
  rw [E.lower,right,right,E.lower,Matrix.mulVec_neg]

include hu hv in
theorem both : ∃ k : R.native.K, positive E k = Y ∧ negative E k = Z := by
  let g : R.space.realGroup :=
    ⟨linear E Y Z hu hv,invariant E Y Z hu hv,real E Y Z hu hv⟩
  let c : R.native.K := ⟨SiegelSeed.lift g,by
    change (rep R _).val ∈ R.space.compactGroup
    rw [projects]
    exact ⟨g.prop,graded E Y Z⟩⟩
  have he : rep R (c⁻¹).val⁻¹ = g := by
    rw [Subgroup.coe_inv,inv_inv]
    exact projects _
  refine ⟨c⁻¹,?_,?_⟩
  · apply Matrix.ext_of_mulVec_single
    intro j
    rw [positive,E.block,he]
    exact (left E Y Z _).trans (congrArg (Y *ᵥ ·) (E.top_e _))
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [negative,E.block,he]
  exact (right E Y Z _).trans (congrArg (Z *ᵥ ·) (E.bottom_e _))

end BMSZ.Theory.SiegelTranslate
