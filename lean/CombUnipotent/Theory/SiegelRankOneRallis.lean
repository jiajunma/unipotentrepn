import CombUnipotent.Theory.SiegelRankOneAverage

/-! # Lemma 7.9(d) at k = 2 from the compact oscillator and rank-one structure -/

noncomputable section

namespace BMSZ.Theory.SiegelRankOne
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module

open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open QuotientDual StarExact Family Family.SiegelFactors
attribute [local instance] model_poly polynormable_quotient first_quotient full_smul
  dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable (P : SiegelProblem)

variable {P} (H : Data P) (hc : P.s = .Cstar) (hk : P.xs.sum = 2)
  (hn : ∀ i, SphericalFree P.family i)

include H hc hk hn

theorem of_oscillator (Z : P.family.Residue (Lower P.xs)) : P.Rallis :=
  rallis H hc hk (fun i ↦ noFixed (plain P hc hk) i (hn i)) Z

theorem iff_residue : P.Rallis ↔ Nonempty (P.family.Residue (Lower P.xs)) := by
  constructor
  · intro h
    cases h with
    | direct he => exact (he hc).elim
    | residual _ Z => exact ⟨Z⟩
  · exact fun h ↦ h.elim (of_oscillator H hc hk hn)

end BMSZ.Theory.SiegelRankOne
