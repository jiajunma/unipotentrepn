import CombUnipotent.Theory.SiegelBoundaryLower

/-! # Trivial phases for balanced tests in types C, M and D-star -/

noncomputable section

namespace BMSZ.Theory.SiegelBoundary
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelSeed
open Diagonal.Forms
open Cutoff
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
variable (P : SiegelProblem)
variable (i : Cases P.s P.xs) (D : Frame P.R.space)

theorem balanced (hs : P.s = .C ∨ P.s = .M ∨ P.s = .Dstar)
    {g : P.R.G} (hg : Keeps D.X (rep P.R g)) :
    SiegelSeed.phase (P.family.d i) D g = 1 := by
  apply phase_trivial _ D (P.family.phase i) _ hg
  intro k hk hx
  have he := SiegelFrobenius.balanced P i hs ⟨k,hk⟩
  change (P.family.χ i).val k * vacuum (P.family.d i) k =
    if i.val.2 then Moment.determinant P.R.native.defining.data.rep k else 1 at he
  rw [twist_one P i D hx,one_mul] at he
  rw [he]
  split
  · exact full_one D hx hk
  rfl

end BMSZ.Theory.SiegelBoundary
