import CombUnipotent.Theory.JAMSPrincipalShift

/-! # Vanishing of the whole highest weight functional at the principal orbit -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Orbit BMSZ.Counting.ComplexGroups
open BMSZ.Analysis BMSZ.Analysis.RootDensity BMSZ.Analysis.SectionTen.InductionStep
open DualPart
open BMSZ.Counting.Roots (principalRows)

theorem principal_weight_zero (s : Signature) (hm : s.kind ≠ .M) (x : (family s.kind).Lie s.dim) :
    Family.weight (Neutral.values (principalRows (s.dim / 2) (.classical s.kind))) x = 0 := by
  unfold Family.weight
  apply Finset.sum_eq_zero
  intro i _
  split
  · rename_i hi
    rw [principal_parameter_rank s] at hi
    rw [principal_shift s hm i.val hi]
    simp
  · rfl

end BMSZ.Theory.Paper.JAMS.Family
