import CombUnipotent.Theory.JAMSTripleParameters
import CombUnipotent.CountingProof.StringParity

/-! # Leading entries and residual zeros of the standard principal strings -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Orbit BMSZ.Counting.ComplexGroups
open BMSZ.Analysis BMSZ.Analysis.RootDensity BMSZ.Analysis.SectionTen.InductionStep
open DualPart
open BMSZ.Counting.Roots (principalRows)

theorem neutral_principal_entry {xs : DualPart} {m : ℕ} (h : Neutral.positives xs =
    Neutral.rowWeights m) (i : ℕ) :
    (Neutral.values xs).getD i 0 = Int.ofNat (m - 1 - 2 * i) := by
  unfold Neutral.values Neutral.parameter
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hi : i < m / 2
  · rw [List.getElem?_append_left (by simpa only [Neutral.row_length] using hi)]
    unfold Neutral.rowWeights
    rw [List.getElem?_map, List.getElem?_range hi]
    simp
  · rw [List.getElem?_append_right (by rw [Neutral.row_length]; omega)]
    rw [List.getElem?_replicate]
    have hzero : m - 1 - 2 * i = 0 := by omega
    split <;> simp [hzero]

theorem principal_positives (r : ℕ) (k : Kind) :
    Neutral.positives (principalRows r (.classical k)) = Neutral.rowWeights
      (match k with
       | .B | .M => 2*r
       | .C | .Cstar => 2*r+1
       | .D | .Dstar => 2*r-1) := by
  cases k <;>
    by_cases hr : r = 0 <;>
      simp [principalRows, hr, Neutral.positives, Neutral.rowWeights]

theorem principal_parameter_rank (s : Signature) :
    (Neutral.values (principalRows (s.dim / 2) (.classical s.kind))).length = s.dim / 2 := by
  rw [Neutral.values_length]
  have h := s.valid
  cases e : s.kind <;>
    simp [e, principalRows, Signature.dim, BMSZ.Analysis.RootDensity.Valid] at h ⊢ <;>
    (try split_ifs) <;> (try simp_all) <;> omega

end BMSZ.Theory.Paper.JAMS.Family
