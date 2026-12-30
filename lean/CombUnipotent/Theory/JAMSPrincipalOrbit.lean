import CombUnipotent.Theory.JAMSPrincipalWeight
import CombUnipotent.CountingProof.DualRows
import CombUnipotent.Theory.JAMSClassicalCompact

/-! # Admissibility of the principal dual partitions on the actual signatures -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.RootDensity
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Theory BMSZ.Theory.InducedUnitary
open BMSZ.Orbit
open BMSZ.Analysis.OpenCell.Compact BMSZ.Theory.UnitaryLift
open BMSZ.Counting.Roots (principalRows principal_rows_parity)
open BMSZ.Counting.DualGroup (principal_sorted principal_size)

theorem principal_dual_orbit (r : ℕ) (k : Kind) :
    DualOrbit (principalRows r (.classical k)) (Counting.root k) := by
  refine ⟨principal_sorted r (.classical k), fun x hx ↦ (principal_rows_parity r (.classical k) x hx).1, ?_, ?_⟩
  · rw [principal_size]
    cases k <;> simp [BMSZ.Counting.DualGroup.dimension, Counting.root] <;> omega
  · intro d hd
    have hn : d ∉ principalRows r (.classical k) := by
      intro hx
      have h : d % 2 = (DualPart.oddRows (Counting.root k)).toNat :=
        (principal_rows_parity r (.classical k) d hx).2
      have hb := badParity_add (Counting.root k)
      omega
    rw [List.count_eq_zero.mpr hn]

end BMSZ.Theory.Paper.JAMS.Family
