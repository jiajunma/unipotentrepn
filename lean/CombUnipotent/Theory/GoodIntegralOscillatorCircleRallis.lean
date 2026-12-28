import CombUnipotent.Theory.GoodIntegralOscillatorCircleVacua
import CombUnipotent.Theory.GoodIntegralOscillatorCircleMean

/-! # The exact rank-one comparison from the actual closed upper map -/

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


open ClassicalSpace
open Analysis.SectionTen.Moment
open Complex (I)
open Module SiegelSeed SiegelCircle

namespace Circle

open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open Family.SiegelFactors
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large


open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds

variable (P : SiegelProblem) (hc : P.s = .Cstar) (hk : P.xs.sum = 2)

open StarExact.IntegralTests
open SiegelResidual (chart)
variable (p : (∀ i, P.family.space i) →L[ℂ] (SiegelResidual.factor P.factors).X)
  (hp : Function.Injective p)
  (he : ∀ g x, p (piAct P.family.action g x) = (SiegelResidual.factor P.factors).τ g (p x))

include hc hk hp he in
theorem kernel_eq (hcl : IsClosed (Set.range p)) :
    (SiegelCharacter.average (chart P.factors)).ker = p.range := by
  refine le_antisymm ?_ (zero_mean P hc hk p he)
  apply kernel (chart P.factors) P.setup hc hk (P.factors.natural _) hcl
  · rintro g _ ⟨x,rfl⟩
    exact ⟨_,he g x⟩
  · exact first P hc hk p hp he true
  exact first P hc hk p hp he false

include hc hk

theorem upper (c : SiegelFrobenius.ClosedSum P.factors) : SiegelCharacter.Upper P.factors := by
  let u := fun i ↦ Classical.choice (SiegelFrobenius.copy P.factors i (SiegelBoundary.upper P))
  let f := SiegelResidual.upper P.factors u
  have hi := SiegelResidual.upper_injective P.factors u hc c (SiegelPowers.separate P c)
  have hh := SiegelResidual.upper_equivariant P.factors u
  exact ⟨f,hi,hh,kernel_eq P hc hk f hi hh (SiegelResidual.closed_upper P.factors c f hh)⟩

theorem rallis (c : SiegelFrobenius.ClosedSum P.factors) : P.Rallis :=
  SiegelCharacter.of_upper P.factors (LowerFamily.Z P hc) hk P.setup hc (upper P hc hk c)

end Circle

open ClassicalGroup.Family
variable (P : SiegelProblem) (hc : P.s = .Cstar) (hk : P.xs.sum = 2)
include hc hk

theorem CW.FullAt.rank_one (c : CW.FullAt P.R) : P.Rallis :=
  Circle.rallis P hc hk (c.upper P.factors)

theorem CW.ClosedAt.rank_one (c : CW.ClosedAt P.R) : P.Rallis :=
  Circle.rallis P hc hk (c (CW.upper_module P.family) (CW.series_module P.factors))

end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
