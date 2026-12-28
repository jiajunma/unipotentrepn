import CombUnipotent.Theory.SiegelFourierOrbit

/-! # All compact-finite scalar sections are trigonometric polynomials -/

noncomputable section

namespace BMSZ.Theory.SiegelFourier
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open ClassicalSpace Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open OrthogonalSum
open Analysis.SectionTen.Moment.Fock.Schrodinger
open Complex (I)

open Family Family.SiegelFactors

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
open MeasureTheory Diagonal.Forms Cutoff
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections R} (B : ScalarSection u ψ L)
variable (hs : Setup s xs q) (hc : s = .Cstar) (hk : xs.sum = 2)
  (hψ : u.frame.native.Natural ψ)

include B hs hc hk hψ

theorem circle (D : SiegelRankOne.Compact R L.τ) : D.alg.Circle := by
  refine ⟨fun b ↦ exists_weight B hs hc hk hψ D _,?_⟩
  refine exhaustive (character hc hk F) (continuous hc hk F) R.dk D.alg.act ?_
    (orbit B D) (unitary hc hk F) ?_ ?_
  · intro a b x
    apply Subtype.ext
    rw [D.compact,D.compact,D.compact,map_mul,map_mul]
    rfl
  · intro x
    apply Subtype.ext
    rw [D.compact,map_one,map_one]
    rfl
  · intro a b h x
    apply Subtype.ext
    rw [D.compact,D.compact]
    exact factors B hs hc hk hψ _ h

end BMSZ.Theory.SiegelFourier
