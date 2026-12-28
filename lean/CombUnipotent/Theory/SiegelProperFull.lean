import CombUnipotent.Theory.SiegelProperTransfer

/-! # Comparison of simple types with the ordinary two-sided action -/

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

variable (S : ScalarSection u ψ L) {W : Submodule ℂ L.X}

namespace Domain
variable {E S} (D : Domain E S C n)
include D

theorem full (hv : V ≤ C.primary) (h : TypeOf L χ V) : SiegelRegular.Full (portion E S V) where
  finite := (D.finite hv).mpr h.finite
  stable := D.both h.stable
  nonzero := (D.nonzero hv).mpr h.nonzero
  simple := by
    intro T ht hs hn
    have he := D.onto (ht.trans (Submodule.map_mono hv))
    have hu : D.pull T ≤ C.primary := inf_le_left
    have hl : D.pull T ≤ V := D.recover hu hv (he.le.trans ht)
    have hx : D.pull T ≠ ⊥ := (D.nonzero hu).mp (by rw [he]; exact hn)
    have hy := h.simple (D.pull T) hl (D.preimage hs) hx
    exact (Submodule.map_mono hy).trans he.le

theorem simple (hv : V ≤ C.primary) (h : SiegelRegular.Full (portion E S V)) : TypeOf L χ V where
  finite := (D.finite hv).mp h.finite
  stable := by
    have he : StableUnder L χ (D.pull (portion E S V)) := D.preimage h.stable
    rwa [D.back hv] at he
  nonzero := (D.nonzero hv).mp h.nonzero
  simple := by
    intro W hw hs hn
    apply D.recover hv (hw.trans hv)
    exact h.simple (portion E S W) (Submodule.map_mono hw) (D.both hs)
      ((D.nonzero (hw.trans hv)).mpr hn)

end Domain

end BMSZ.Theory.SiegelProper
