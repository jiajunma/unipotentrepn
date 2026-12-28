import CombUnipotent.Theory.SiegelWittUnitary

/-! # Graph and volume in the basis of the compact isotropic plane -/

noncomputable section

namespace BMSZ.Theory.SiegelWitt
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

namespace Basis
variable (E : Basis u Q)

variable (a : R.native.K)

theorem up : Isometry Q (E.frame.block E.frame.top a.val) := by
  apply isometry
  · intro x y
    rw [E.block,E.block,(E.compact a _ _).1,E.top_e,E.top_e]
  intro x y
  rw [E.block,E.block,(E.metric_blocks a _ _).1,E.top_e,E.top_e]

theorem down : Isometry Q (E.frame.block E.frame.bottom a.val) := by
  apply isometry
  · intro x y
    rw [E.block,E.block,(E.compact a _ _).2,E.bottom_e,E.bottom_e]
  intro x y
  rw [E.block,E.block,(E.metric_blocks a _ _).2,E.bottom_e,E.bottom_e]

def Z : Matrix ι ι ℂ := E.frame.block E.frame.top a.val * (E.frame.block E.frame.bottom a.val)ᴴ

theorem real : Isometry Q (E.Z a) := (E.up a).mul (E.down a).adjoint

theorem graph : E.frame.block E.frame.top a.val = E.Z a * E.frame.block E.frame.bottom a.val := by
  rw [Z,mul_assoc,(E.down a).unitary,mul_one]

def model {G : Chart S Q n} (h : G.Z = E.Z) : Model G where
  toFrame := E.frame
  graph a := h.symm ▸ E.graph a
  volume a := (E.down a).volume

variable {G : Chart S Q n} (h : G.Z = E.Z)

theorem graded : (E.model h).Graded := ⟨E.upper,E.lower⟩

theorem balanced : Balanced (E.model h) := ⟨E.bilinear,E.hermitian⟩

end Basis

end BMSZ.Theory.SiegelWitt
