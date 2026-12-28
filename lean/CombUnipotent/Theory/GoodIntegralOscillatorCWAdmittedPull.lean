import CombUnipotent.Theory.GoodIntegralOscillatorCWAdmittedUpper

/-! # Compact admissibility of each lower lift from its reciprocal embedding -/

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


open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open InducedUnitary (operators)

namespace CW.Images
attribute [local instance] dk_inv
variable {R : ClassicalGroup}
open WavefrontRow.Incidence.Germs (action)
open Moment
variable {A B : Theory.Action R.G}
open SiegelResidual

open WavefrontRow.Incidence.Germs.Column
namespace Ordinary

variable {D : LocalData} [LocalAssumptions D] (r : characters R ∈ D.characters R.G)
variable {X Y : Type}
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  {t : R.G →* (X →L[ℂ] X)} {u : R.G →* (Y →L[ℂ] Y)}
  (ht : ModuleOf R t) (hu : ModuleOf R u) {l k : ℕ}

include ht hu in
theorem pull (m : Rank R u) (f : X →L[ℂ] Y)
    (e : ∀ g x, f (t g x) = u g (f x)) (hi : Function.Injective f) : Rank R t := by
  have := ht.frechet.poly
  have := ht.frechet.t2
  have := hu.frechet.poly
  have := hu.frechet.t2
  let A := WavefrontRow.Incidence.Germs.action t
  let B := WavefrontRow.Incidence.Germs.action u
  exact (admitted_of_injective (.base A ht) ⟨.base B hu,m⟩ f e hi).2

open SiegelFrobenius Family.SiegelFactors
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large

theorem lower_rank (P : SiegelProblem) (Z : P.family.Residue (Lower P.xs))
    {L : Sections P.R} (B : Dual P.factors L) (j : Lower P.xs)
    (e : SiegelResidual.Image P.factors Z B j) (hs : SiegelResidual.Simple Z) :
    Rank P.R (residual (Z.d j).ambient) := by
  have t := ModuleOf.lift (Z.d j) (Z.phase j)
  have u := dual_module P.factors B
  exact pull t u (scalar_rank B u) e.map e.equivariant (e.injective hs)

end Ordinary
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
