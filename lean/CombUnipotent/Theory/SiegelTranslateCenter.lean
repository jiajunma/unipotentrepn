import CombUnipotent.Theory.SiegelTranslateDeterminant

/-! # Simultaneous negation and the center of the compact action -/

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

variable (a k : R.native.K)

def minusElement (R : ClassicalGroup) : R.space.realGroup := by
  refine ⟨LinearEquiv.neg ℂ,?_,?_⟩
  · intro v w
    change R.space.B (-v) (-w) = _
    rw [map_neg R.space.B,LinearMap.neg_apply,map_neg,neg_neg]
  intro v
  exact map_neg R.space.J v

def minus (R : ClassicalGroup) : R.native.K := by
  refine ⟨SiegelSeed.lift (minusElement R),?_⟩
  change (rep R _).val ∈ R.space.compactGroup
  rw [projects]
  exact ⟨(minusElement R).prop,fun v ↦ map_neg R.space.L v⟩

theorem minus_apply (v : R.V) : (rep R (minus R).val⁻¹).val v = -v := by
  rw [map_inv]
  have he : rep R (minus R).val = minusElement R := projects _
  rw [he]
  rfl

theorem positive_minus : positive E (minus R) = -1 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [positive,E.block,minus_apply,map_neg,E.top_e,Matrix.neg_mulVec,Matrix.one_mulVec]

theorem negative_minus : negative E (minus R) = -1 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [negative,E.block,minus_apply,map_neg,E.bottom_e,Matrix.neg_mulVec,Matrix.one_mulVec]

theorem central : E.Z (a * minus R) = E.Z a := by
  rw [matrix,positive_minus,negative_minus,Matrix.conjTranspose_neg,Matrix.conjTranspose_one]
  simp

include E in
theorem sign : determinant R (minus R) = 1 := by
  rw [kernel E,positive_minus,negative_minus]

include E in
theorem trivial (hn : Model.Normalized S n) (v : L.X) : L.τ (minus R).val v = v := by
  apply S.inj
  ext1 a
  rw [SiegelBarrier.shift]
  exact SiegelRotation.constant E hn _ _ (central E a) v

theorem special (hm : Odd (Fintype.card ι)) (hk : determinant R k = 1) :
    ∃ k' : R.native.K, (positive E k').det = 1 ∧ (negative E k').det = 1 ∧
      ∀ a, E.Z (a*k') = E.Z (a*k) := by
  have he := (kernel E k).mp hk
  have hp : (positive E k).det * (positive E k).det = 1 := isometry_det (E.up k)
  rcases mul_self_eq_one_iff.mp hp with ht|ht
  · exact ⟨k,ht,he.symm.trans ht,fun _ ↦ rfl⟩
  refine ⟨k * minus R,?_,?_,fun a ↦ ?_⟩
  · rw [positive_mul,positive_minus,neg_mul,one_mul,Matrix.det_neg,ht,hm.neg_one_pow]
    norm_num
  · rw [negative_mul,negative_minus,neg_mul,one_mul,Matrix.det_neg,← he,ht,hm.neg_one_pow]
    norm_num
  rw [← mul_assoc,central]


theorem mask (a : R.native.K) (hk : determinant R k = 1) :
    SiegelComponent.mask (determinant R) (a*k) = SiegelComponent.mask (determinant R) a := by
  rw [SiegelComponent.mask,SiegelComponent.mask,map_mul,hk,mul_one]

theorem opposite (hk : determinant R k = -1) :
    SiegelComponent.mask (determinant R) (a*k) = 1 - SiegelComponent.mask (determinant R) a := by
  rw [SiegelComponent.mask,SiegelComponent.mask,map_mul,hk]
  ring

theorem quaternionic (k : R.native.K) : SiegelComponent.mask 1 k = 1 := by
  simp only [SiegelComponent.mask,MonoidHom.one_apply]
  norm_num

end BMSZ.Theory.SiegelTranslate
