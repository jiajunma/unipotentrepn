import CombUnipotent.Theory.SiegelProperFull

/-! # Domains for the three group rows -/

noncomputable section

namespace BMSZ.Theory.SiegelProper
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
open SiegelRotation
open GoodIntegral.Directional Filter Topology
open scoped ContDiff
open SiegelMinor
open SiegelTranslate
open SiegelHighest SiegelJet
open scoped Matrix Matrix.Norms.Operator
open SiegelRegular

open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

open SiegelResidual GoodIntegral.OscillatorChoice.Rallis
variable (P : SiegelProblem)


theorem ordinary {m : ℕ} {Q : Form (Fin m) false}
    (E : SiegelWitt.Basis P.factors.chart Q) (hs : P.s = .C ∨ P.s = .M) :
    Domain E (sections P) (SiegelComponent.split P hs) (P.xs.sum/2) where
  sheet := by
    refine ⟨fun _ ↦ ⟨rfl,?_⟩,by simp⟩
    rw [SiegelWitt.rank P E hs]
    exact ⟨_,rfl⟩
  normalized := SiegelGraph.normalized P (hs.imp_right Or.inl)
  support v := by
    rw [SiegelComponent.first_support]
    constructor
    · intro h a ha
      exact h a ((sq_eq_one_iff.mp (determinant_square P.R a)).resolve_left ha)
    intro h a ha
    exact h a (by rw [ha]; norm_num)

theorem quaternion {m : ℕ} {Q : Form (Fin m) true}
    (E : SiegelWitt.Basis P.factors.chart Q) (hs : P.s = .Dstar) :
    Domain E (sections P) (connected (factor P.factors)) (P.xs.sum/2) where
  sheet := ⟨by simp,fun _ ↦ rfl⟩
  normalized := SiegelGraph.normalized P (.inr (.inr hs))
  support v := ⟨fun _ _ ha ↦ (ha rfl).elim,fun _ ↦ ⟨v,rfl⟩⟩

end BMSZ.Theory.SiegelProper
