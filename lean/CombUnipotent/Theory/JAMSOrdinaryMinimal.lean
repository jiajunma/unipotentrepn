import CombUnipotent.Theory.JAMSOrdinaryPiece
import CombUnipotent.Theory.JAMSUnitaryOneOne

/-! # The ordinary obstruction in all signatures of total size at least three -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Orbit BMSZ.Theory.InducedUnitary
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ.Theory.Paper.JAMS.RankTwo BMSZ.Theory.Paper.JAMS.Minimal
open BMSZ.Theory.Paper.JAMS.PolarPath
open scoped Real ComplexConjugate
open BMSZ.Theory.Paper.JAMS.Highest

theorem no_ordinary_minimal {z : Signs} (hn : 3 ≤ z.1+z.2) {X : Action (Unitary false z)} (h :
    SpecialUnitary false z [z.1+z.2-1,1] X) :
    False := by
  haveI : Nontrivial X.V := h.1.2.1.1
  obtain ⟨d, hc, hk, i, j, hij, hi, hj, hD, hI⟩ := ordinary_special_pair hn h
  haveI : PolynormableSpace ℂ X.V := hc.1
  haveI : SeparatingDual ℂ X.V := SectionTen.Moment.separating
  obtain ⟨S, hN, hF, hs⟩ := ordinary_finite_piece (X := X) hc
  haveI : Nontrivial S := hN
  haveI : FiniteDimensional ℂ S := hF
  have hst := ordinary_flow_on_piece (X := X) S hs
  have hA := ordinary_remove_phase S (hst _ _ hi)
  obtain ⟨he, hf⟩ := ordinary_extract_pair S (hst _ _ hD) (hst _ _ hI)
  obtain ⟨u, hu, hup⟩ := ordinary_flow_return (X := X) hi
  obtain ⟨w, hw, hwp⟩ := ordinary_flow_return (X := X) hj
  exact ordinary_pair_obstruction hu hup hw hwp (minor_root_commutator (d := d) hij)
    (ordinary_root_product (X := X) hn hk i j hij) S hA he hf

end BMSZ.Theory.Paper.JAMS
