import CombUnipotent.Theory.SiegelProperComponent

/-! # The graph component as a compact quotient -/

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

open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Bool}
open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {R : ClassicalGroup} {L : Sections R}
  {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {i : Cases s xs} {u : F.Coordinates i}
  {ψ : u.frame.native.large →* ℂ}


variable {χ : R.native.K →* ℂ} {V : Submodule ℂ L.X}
    {f g : End ℂ L.X} {C : Components L χ}

variable {S : ScalarSection u ψ L} {m n : ℕ} {Q : Form (Fin m) b}
  {A₀ : Operators C b}


variable (E : SiegelWitt.Basis u Q)

theorem continuous : Continuous E.Z := by
  apply continuous_matrix
  intro i j
  simpa only [Q.entry] using SiegelCompact.continuous E (Q.sharp (SiegelGenerator.unit j i))

namespace Sheet
variable (c : Sheet m b χ)
include c E

theorem compact : CompactSpace (First χ) := by
  apply (isCompact_iff_compactSpace (s := {k : R.native.K | χ k = 1})).mp
  apply IsClosed.isCompact
  cases b
  · rw [(c.ordinary rfl).1]
    apply isClosed_eq _ continuous_const
    simpa only [← SiegelTranslate.component E] using (continuous E).matrix_det
  rw [c.quaternion rfl]
  exact isClosed_eq continuous_const continuous_const

theorem graph_continuous : Continuous (c.graph E) :=
  ((continuous E).comp continuous_subtypeVal).subtype_mk _

theorem quotient : IsQuotientMap (c.graph E) := by
  have := c.compact E
  have h := c.graph_continuous E
  exact h.isClosedMap.isQuotientMap h (c.onto E)

theorem space : CompactSpace (H Q) := by
  have := c.compact E
  constructor
  rw [← (c.onto E).range_eq]
  exact isCompact_range (c.graph_continuous E)

end Sheet

end BMSZ.Theory.SiegelProper
