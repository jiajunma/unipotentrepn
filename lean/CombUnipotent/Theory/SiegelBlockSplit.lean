import CombUnipotent.Theory.SiegelBlockAxis

/-! # Recovering the ambient space from the two coordinate forms -/

noncomputable section

namespace BMSZ.Theory.SiegelBlock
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

open Analysis.Polar.Lie GoodDirections GoodIntegral.Directional
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open scoped Matrix.Norms.Operator
open SiegelLength


variable {G : Chart S Q n} (B : Model G)

/-- Two Gram identities in fixed coordinates. No conditions on group
curves or on the action in the section model enter this definition. -/
structure Balanced : Prop where
  bilinear : ∀ v w, R.space.B v w =
    B.top v ⬝ᵥ Q.J *ᵥ B.top w - B.bottom v ⬝ᵥ Q.J *ᵥ B.bottom w
  hermitian : ∀ v w, R.space.B v (R.space.J w) =
    B.top v ⬝ᵥ star (B.top w) - B.bottom v ⬝ᵥ star (B.bottom w)

include B in
theorem dimension : finrank ℂ R.V = finrank ℂ ((ι → ℂ) × (ι → ℂ)) := by
  have he : finrank ℂ R.V = R.sig.dim := by
    rw [← R.space.gradingSignature_sum,R.native.matched.signature]
    rfl
  rw [he,Module.finrank_prod,B.basis.finrank_eq,← two_mul,u.frame.native.dim_X]

theorem separates (v : R.V) (h : ∀ w, R.space.B w v = 0) : v = 0 := by
  by_contra hn
  have ht := R.space.pos v hn
  rw [R.space.L_move,R.space.B_swap,h,mul_zero,mul_zero,Complex.zero_re] at ht
  exact lt_irrefl _ ht

namespace Balanced
variable {B} (h : Balanced B)
include h

theorem bijective : Function.Bijective (B.top.prod B.bottom) := by
  have hi : Function.Injective (B.top.prod B.bottom) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have hu : B.top v = 0 := congrArg Prod.fst hv
    have hl : B.bottom v = 0 := congrArg Prod.snd hv
    apply separates v
    intro w
    rw [h.bilinear,hu,hl]
    simp
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (dimension B)).mp hi⟩

def split : R.V ≃ₗ[ℂ] ((ι → ℂ) × (ι → ℂ)) :=
  LinearEquiv.ofBijective (B.top.prod B.bottom) h.bijective

def off (Y : Matrix ι ι ℂ) : End ℂ R.V :=
  h.split.symm.toLinearMap.comp
    ((Y.mulVecLin.comp B.bottom).prod ((Q.sharp Y).mulVecLin.comp B.top))

theorem top (Y : Matrix ι ι ℂ) (w : R.V) :
    B.top (h.off Y w) = Y *ᵥ B.bottom w :=
  congrArg Prod.fst (h.split.apply_symm_apply ((Y *ᵥ B.bottom w), (Q.sharp Y *ᵥ B.top w)))

theorem bottom (Y : Matrix ι ι ℂ) (w : R.V) :
    B.bottom (h.off Y w) = Q.sharp Y *ᵥ B.top w :=
  congrArg Prod.snd (h.split.apply_symm_apply ((Y *ᵥ B.bottom w), (Q.sharp Y *ᵥ B.top w)))

end Balanced

end BMSZ.Theory.SiegelBlock
