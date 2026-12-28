import CombUnipotent.Theory.SiegelDistributionModulus

/-! # Source invariance in the given oscillator for every appearing diagram -/

noncomputable section

namespace BMSZ.Theory.SiegelDistribution
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open ClassicalSpace SiegelSeed CompactFrame
variable {S A U R : ClassicalGroup} {l m n : ℕ} {d : ClassicalGroup.Diagram S A U R l m n}
  {D : Frame R.space} {k : K n} (a : Aligned D d.D₀.howe d.D₀.basis k)

theorem implemented (d : ClassicalGroup.Diagram S A U R l m n)
    (k : K n) (g : R.G) (u : S.G) :
    (matrix d.D₀.basis k (rep R g) (rep S u)).Implements
      (moved k (d.ambient.atPoint (g,u))) :=
  moved_implements d.D₀.basis k _ _ _ (d.D₀.implements (g,u))

variable {r κ : ℕ} (h : Appears S.sig A.sig U.sig r κ) (ph : d.Phases)
include h ph

theorem source_positive (u : S.G) : (d.ambient.atPoint (1,u)).Positive := by
  have hp := SiegelVacuum.positive d h ph u
  rw [SiegelVacuum.overlap_eq,Oscillator.vacuum_eq] at hp
  exact hp

include a in
theorem invariant (u : S.G) (v : Model n) :
    evaluation k (Symplectic.source d.ambient u v) = evaluation k v := by
  have hx : Keeps D.X (rep R 1) := by rw [map_one]; exact fun _ h ↦ h
  have hy : Keeps D.Y (rep R 1) := by rw [map_one]; exact fun _ h ↦ h
  change evaluation k ((d.ambient.atPoint (1,u)).op v) = _
  rw [eigen k _ _ (vertical a hx _) (implemented d k 1 u),
    amp_positive k _ _ (vertical a hx _) (implemented d k 1 u) (horizontal a hy _)
      (source_positive h ph _)]
  exact (congrArg (· * evaluation k v) (density_identity a hx (rep S u) (map_one _))).trans
    (one_mul _)

end BMSZ.Theory.SiegelDistribution
