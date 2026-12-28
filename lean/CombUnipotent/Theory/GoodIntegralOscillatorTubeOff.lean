import CombUnipotent.Theory.GoodIntegralOscillatorTubeForms

/-! # Infinitesimal isometries between opposite grades -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


namespace Tube
open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient)
open Fischer Fischer.Skew Fischer.Skew.Compact Fischer.Skew.Compact.Casimir
open ClassicalGroup.Family.SiegelFactors

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}
open SiegelSeed
open scoped Matrix
open Analysis.OpenCell.Compact
open Analysis.Polar.Lie (real)
open ClassicalSpace
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large
variable {E : SiegelGraph.Frame u (Point (Fin n))}

namespace Standard
variable (h : Standard E)

variable (Y : MatrixSpace n)

def off : End ℂ R.V :=
  h.split.symm.toLinearMap.comp
    ((Y.mulVecLin.comp E.bottom).prod (Yᴴ.mulVecLin.comp E.top))

theorem above (w : R.V) : E.top (h.off Y w) = Y *ᵥ E.bottom w :=
  congrArg Prod.fst (h.split.apply_symm_apply ((Y *ᵥ E.bottom w), (Yᴴ *ᵥ E.top w)))

theorem below (w : R.V) : E.bottom (h.off Y w) = Yᴴ *ᵥ E.top w :=
  congrArg Prod.snd (h.split.apply_symm_apply ((Y *ᵥ E.bottom w), (Yᴴ *ᵥ E.top w)))

theorem skew_dot (he : Yᵀ = -Y) (x y : Vec n) :
    Y *ᵥ x ⬝ᵥ y = -(x ⬝ᵥ Y *ᵥ y) := by
  have ht : Y *ᵥ x = x ᵥ* Yᵀ := by rw [← Matrix.mulVec_transpose,Matrix.transpose_transpose]
  rw [ht,← Matrix.dotProduct_mulVec,he,Matrix.neg_mulVec,dotProduct_neg]

theorem skew (ht : Yᵀ = -Y) (hu : Yᴴᵀ = -Yᴴ) (v w : R.V) :
    R.space.B (h.off Y v) w + R.space.B v (h.off Y w) = 0 := by
  simp only [h.form,h.above,h.below,skew_dot _ ht,skew_dot _ hu]
  ring

theorem orthogonal (v w : R.V) :
    R.space.B (h.off Y v) (R.space.J w) + R.space.B v (R.space.J (h.off Y w)) = 0 := by
  simp only [h.dual,h.above,h.below,SiegelBlock.hermitian,Matrix.conjTranspose_conjTranspose]
  ring

theorem commutes (ht : Yᵀ = -Y) (hu : Yᴴᵀ = -Yᴴ) (w : R.V) :
    R.space.J (h.off Y w) = h.off Y (R.space.J w) := by
  apply sub_eq_zero.mp
  apply SiegelBlock.separates
  intro v
  rw [map_sub,sub_eq_zero]
  exact add_left_cancel ((h.orthogonal Y v w).trans (h.skew Y ht hu v (R.space.J w)).symm)

def lie (ht : Yᵀ = -Y) (hu : Yᴴᵀ = -Yᴴ) : real R.space :=
  ⟨h.off Y,h.skew Y ht hu,h.commutes Y ht hu⟩

end Standard
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
