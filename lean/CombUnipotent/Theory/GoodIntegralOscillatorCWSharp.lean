import CombUnipotent.Theory.GoodIntegralOscillatorCWChainTwo
import CombUnipotent.Theory.SiegelBoundsAll

/-! # Exact lengths on the six actual series from the registered comparison -/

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
open SiegelFrobenius Family.SiegelFactors
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open SiegelSeed Diagonal.Forms
namespace Sharp
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large
variable (P : SiegelProblem)

open SiegelLength

theorem exact_length (w : P.Rallis) (b : Bounds P) (i : Characters P.s) (r : ℕ) :
    AtMost (P.factors.series i).τ r ↔ width P.s P.xs.sum (P.factors.ψ i) ≤ r := by
  refine ⟨fun e ↦ ?_,fun h _ c ↦ (b i _ c).trans h⟩
  by_cases h : P.s = .B ∨ P.s = .D
  · exact e _ (two P h w b i)
  by_cases hc : P.s = .Cstar
  · rw [SiegelTube.unique P hc i] at e
    simpa only [hc,SiegelLength.width] using e _ (residual_chain P hc w)
  have he : P.s = .C ∨ P.s = .M ∨ P.s = .Dstar := by
    cases hs : P.s <;> simp_all
  have hb := SiegelLength.one P.factors i h e _ (direct_chain P hc w)
  rcases he with z|z|z <;>
    simpa only [z,SiegelLength.width,SiegelCriterion.length] using hb

end Sharp

variable {D : LocalData}
    [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)] (P : SiegelProblem)

theorem sharp_all (j : characters P.R ∈ D.characters P.R.G)
    (i : Characters P.s) (r : ℕ) :
    AtMost (P.factors.series i).τ r ↔ SiegelLength.width P.s P.xs.sum (P.factors.ψ i) ≤ r :=
  Sharp.exact_length P (of_characters P j (SiegelLength.bounds_all P)) (SiegelLength.bounds_all P) i r

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
