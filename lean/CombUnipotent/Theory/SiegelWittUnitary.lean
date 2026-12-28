import CombUnipotent.Theory.SiegelWittCompact

/-! # The compact matrix group determined by the null plane -/

noncomputable section

namespace BMSZ.Theory.SiegelWitt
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

/-- Compact isometries in the chosen basis. -/
structure Isometry (Q : Form ι b) (Y : Matrix ι ι ℂ) : Prop where
  unitary : Yᴴ * Y = 1
  compatible : Q.sharp Y = Yᴴ

omit [DecidableEq ι] in
theorem duality {v w : ι → ℂ} (h : ∀ x, x ⬝ᵥ v = x ⬝ᵥ w) : v = w := by
  ext j
  simpa only [single_dotProduct,one_mul] using h (Pi.single j 1)

theorem isometry (Y : Matrix ι ι ℂ)
    (p : ∀ x y, Y *ᵥ x ⬝ᵥ Q.J *ᵥ Y *ᵥ y = x ⬝ᵥ Q.J *ᵥ y)
    (r : ∀ x y, Y *ᵥ x ⬝ᵥ star (Y *ᵥ y) = x ⬝ᵥ star y) : Isometry Q Y := by
  have hu : Yᴴ * Y = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [Matrix.one_mulVec,← Matrix.mulVec_mulVec]
    apply star_injective
    apply duality
    intro x
    rw [← SiegelBlock.hermitian,r]
  have hb : Q.sharp Y * Y = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [Matrix.one_mulVec,← Matrix.mulVec_mulVec]
    have hx : Function.Injective Q.J.mulVecLin := by
      have hl : Function.LeftInverse Q.T.mulVecLin Q.J.mulVecLin := by
        intro x
        change Q.T *ᵥ Q.J *ᵥ x = x
        rw [Matrix.mulVec_mulVec,Q.left,Matrix.one_mulVec]
      exact hl.injective
    apply hx
    change Q.J *ᵥ _ = Q.J *ᵥ _
    apply duality
    intro x
    rw [← SiegelBlock.bilinear,p]
  exact ⟨hu,left_inv_eq_right_inv hb (mul_eq_one_comm.mp hu)⟩

namespace Isometry
variable {Y Z : Matrix ι ι ℂ} (h : Isometry Q Y)
include h

theorem adjoint : Isometry Q Yᴴ := by
  rw [← h.compatible]
  constructor
  · rw [h.compatible,Matrix.conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp h.unitary
  rw [Q.square,h.compatible,Matrix.conjTranspose_conjTranspose]

theorem mul (k : Isometry Q Z) : Isometry Q (Y * Z) := by
  constructor
  · rw [Matrix.conjTranspose_mul,mul_assoc,← mul_assoc Yᴴ,h.unitary,one_mul,k.unitary]
  rw [Q.reverse,h.compatible,k.compatible,Matrix.conjTranspose_mul]

theorem volume : ‖Y.det‖ = 1 := by
  have he := congrArg (fun M ↦ ‖Matrix.det M‖) h.unitary
  simp only [Matrix.det_mul,Matrix.det_conjTranspose,norm_mul,norm_star,Matrix.det_one,
    norm_one] at he
  nlinarith [norm_nonneg Y.det]

end Isometry

end BMSZ.Theory.SiegelWitt
