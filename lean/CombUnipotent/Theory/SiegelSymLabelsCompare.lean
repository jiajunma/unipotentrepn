import CombUnipotent.Theory.SiegelSymLabelsShift

/-! # Clearing denominators does not change the compact subspace -/

noncomputable section

namespace BMSZ.Theory.SiegelSymSpectrum
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace
open GoodIntegral.OscillatorChoice.Rallis
open GoodIntegral.OscillatorChoice
attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient Weight)
open Fischer SiegelSymmetric SiegelCongruence SiegelSymCasimir
open Skew.Compact (Adjacent liftWeight)
open ClassicalGroup.Family.SiegelFactors
open Tube (star)
open Fischer.Motion
open scoped Matrix
open Tube (generated contains generated_le stable_generated finite_generated)
open Skew (Entries row)
open MvPolynomial
open SiegelJacobi (entry minor minor_ne)

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}

namespace Picture
variable (D : Picture B n)

variable (H : D.Data) (b : Bool) (a : ℤ)
include H

theorem shift_space {p : Polynomials n} {x : Fin n → ℤ}
    (hp : Model p (liftWeight x a)) :
    generated L (D.embed b (a+1) (minor n n * p)) =
      generated L (D.embed b a p) := by
  have hl : generated L (D.embed b (a+1) (minor n n * p)) ≤
      generated L (D.embed b a p) := by
    apply generated_le (stable_generated _)
    rw [D.shift H]
    exact Submodule.smul_mem _ _ (contains _)
  exact le_antisymm hl ((D.simple H b a hp).simple _ hl (stable_generated _)
    (D.simple H b _ (shifted hp)).nonzero)

end Picture

end BMSZ.Theory.SiegelSymSpectrum
