import CombUnipotent.Theory.SiegelCompactComplex

/-! # Canonical multiplication and differential operators for the graph -/

noncomputable section

namespace BMSZ.Theory.SiegelCompact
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

variable (S : ScalarSection u ψ L) (r : R.CoverData) (hc : Continuous ψ)
  (hn : Model.Normalized S n)

def actions : E.Actions S where
  D := D E S r hc (local_smooth E r hn)
  M := multiply E S
  scalar := scalar E S
  tangent X hr hs := by
    refine ⟨path E X hr hs,(axis E r X hr hs).zero,tangent E X hr hs,fun a v ↦ ?_⟩
    rw [line E S r hc _ _ hr hs]
    exact apply E r X hr hs S hc a v

end BMSZ.Theory.SiegelCompact
