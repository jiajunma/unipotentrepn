import CombUnipotent.Theory.SiegelWittRows

/-! # Lifting lower block matrices to defining endomorphisms -/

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

include E in
theorem bijective : Function.Bijective (E.frame.top.prod E.frame.bottom) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have hu : E.frame.top v = 0 := congrArg Prod.fst hv
    have hl : E.frame.bottom v = 0 := congrArg Prod.snd hv
    apply separates v
    intro w
    rw [E.bilinear,hu,hl]
    simp
  rintro ⟨x,y⟩
  let r := (2:ℂ)⁻¹ • (x+y)
  let s := (2:ℂ)⁻¹ • (x-y)
  refine ⟨(E.e r).val + R.space.L (E.e s).val,?_⟩
  apply Prod.ext
  · change E.frame.top _ = x
    rw [E.top]
    unfold r s
    module
  change E.frame.bottom _ = y
  rw [E.bottom]
  unfold r s
  module

def split : R.V ≃ₗ[ℂ] ((ι → ℂ) × (ι → ℂ)) :=
  LinearEquiv.ofBijective (E.frame.top.prod E.frame.bottom) (bijective E)

def block (Y : Matrix ι ι ℂ) : End ℂ R.V := (split E).symm.toLinearMap.comp
  (E.frame.top.prod (Y.mulVecLin.comp E.frame.bottom))

theorem up (Y : Matrix ι ι ℂ) (v : R.V) :
    E.frame.top (block E Y v) = E.frame.top v :=
  congrArg Prod.fst ((split E).apply_symm_apply (E.frame.top v,Y *ᵥ E.frame.bottom v))

theorem down (Y : Matrix ι ι ℂ) (v : R.V) :
    E.frame.bottom (block E Y v) = Y *ᵥ E.frame.bottom v :=
  congrArg Prod.snd ((split E).apply_symm_apply (E.frame.top v,Y *ᵥ E.frame.bottom v))

theorem ext {v w : R.V} (hu : E.frame.top v = E.frame.top w)
    (hl : E.frame.bottom v = E.frame.bottom w) : v = w :=
  (bijective E).injective (Prod.ext hu hl)

theorem unit (v) : block E 1 v = v := by
  apply ext E (up E _ _)
  rw [down,Matrix.one_mulVec]

theorem product (Y Z : Matrix ι ι ℂ) (v) :
    block E (Y * Z) v = block E Y (block E Z v) := by
  apply ext E
  · rw [up,up,up]
  rw [down,down,down,Matrix.mulVec_mulVec]

def equiv {Y : Matrix ι ι ℂ} (h : Isometry Q Y) : R.V ≃ₗ[ℂ] R.V where
  toLinearMap := block E Y
  invFun := block E Yᴴ
  left_inv v := by
    change block E Yᴴ (block E Y v) = _
    rw [← product,h.unitary,unit]
  right_inv v := by
    change block E Y (block E Yᴴ v) = _
    rw [← product,mul_eq_one_comm.mp h.unitary,unit]

end BMSZ.Theory.SiegelRotation
