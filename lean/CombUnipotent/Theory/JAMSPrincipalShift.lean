import CombUnipotent.Theory.JAMSPrincipalEntries

/-! # The full principal parameter equals twice rho in the five linear classical rows -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Orbit BMSZ.Counting.ComplexGroups
open BMSZ.Analysis BMSZ.Analysis.RootDensity BMSZ.Analysis.SectionTen.InductionStep
open DualPart
open BMSZ.Counting.Roots (principalRows)

theorem principal_shift (s : Signature) (hm : s.kind ≠ .M) (i : ℕ) (hi : i < s.dim / 2) :
    (Neutral.values (principalRows (s.dim / 2) (.classical s.kind))).getD i 0 = (family
      s.kind).twiceRho s.dim i := by
  cases e : s.kind with
  | B =>
      have h := principal_orthogonal_entry s (Or.inl e) i hi
      simpa only [e, BMSZ.Theory.Paper.JAMS.family, Family.twiceRho] using h
  | M => exact (hm e).elim
  | C =>
      have h := principal_symplectic_entry s (Or.inl e) i hi
      simpa only [e, BMSZ.Theory.Paper.JAMS.family, Family.twiceRho] using h
  | Cstar =>
      have h := principal_symplectic_entry s (Or.inr e) i hi
      simpa only [e, BMSZ.Theory.Paper.JAMS.family, Family.twiceRho] using h
  | D =>
      have h := principal_orthogonal_entry s (Or.inr (Or.inl e)) i hi
      simpa only [e, BMSZ.Theory.Paper.JAMS.family, Family.twiceRho] using h
  | Dstar =>
      have h := principal_orthogonal_entry s (Or.inr (Or.inr e)) i hi
      simpa only [e, BMSZ.Theory.Paper.JAMS.family, Family.twiceRho] using h

end BMSZ.Theory.Paper.JAMS.Family
