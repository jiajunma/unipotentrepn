import CombUnipotent.Theory.GoodIntegralOscillatorTubeReal

/-! # The two unitary blocks preserve the form and its companion -/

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

variable (M : MatrixSpace n) (hu : M ∈ Matrix.unitaryGroup (Point (Fin n)) ℂ)

def diagonal : End ℂ R.V :=
  h.split.symm.toLinearMap.comp
    ((Mᵀ.mulVecLin.comp E.top).prod (Mᴴ.mulVecLin.comp E.bottom))

theorem first (v : R.V) : E.top (h.diagonal M v) = Mᵀ *ᵥ E.top v :=
  congrArg Prod.fst (h.split.apply_symm_apply ((Mᵀ *ᵥ E.top v), (Mᴴ *ᵥ E.bottom v)))

theorem second (v : R.V) : E.bottom (h.diagonal M v) = Mᴴ *ᵥ E.bottom v :=
  congrArg Prod.snd (h.split.apply_symm_apply ((Mᵀ *ᵥ E.top v), (Mᴴ *ᵥ E.bottom v)))

include hu

theorem unit (x y : Vec n) : Mᵀ *ᵥ x ⬝ᵥ Mᴴ *ᵥ y = x ⬝ᵥ y := by
  have he : M * Mᴴ = 1 := (Matrix.mem_unitaryGroup_iff.mp hu)
  rw [Matrix.mulVec_transpose,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,he,
    Matrix.one_mulVec]

theorem bilinear (v w : R.V) :
    R.space.B (h.diagonal M v) (h.diagonal M w) = R.space.B v w := by
  rw [h.form,h.form,h.first,h.first,h.second,h.second,unit _ hu,dotProduct_comm
    (Mᴴ *ᵥ E.bottom v),unit _ hu,dotProduct_comm (E.top w)]

theorem hermitian (v w : R.V) : R.space.B (h.diagonal M v) (R.space.J (h.diagonal M w)) =
    R.space.B v (R.space.J w) := by
  have he : M * Mᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hu
  have ht : Mᵀᴴ * Mᵀ = 1 := by
    change Mᴴᵀ * Mᵀ = 1
    rw [← Matrix.transpose_mul,he,Matrix.transpose_one]
  rw [h.dual,h.dual,h.first,h.first,h.second,h.second,SiegelBlock.hermitian,
    SiegelBlock.hermitian,Matrix.mulVec_mulVec,ht,Matrix.one_mulVec,
    Matrix.conjTranspose_conjTranspose,Matrix.mulVec_mulVec,he,Matrix.one_mulVec]

end Standard
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
