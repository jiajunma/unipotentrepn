import CombUnipotent.Theory.JAMSPrincipalDimension
import CombUnipotent.Theory.JAMSTheoremIdeal
import CombUnipotent.Theory.JAMSZeroWeightCriterion

/-! # A generator test on the given action for the principal dual orbit -/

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
open DualPart (orbitDim)

theorem principal_special_iff (s : Signature) (hm : s.kind ≠ .M) (X : Action (standardGroup s).G) :
    SpecialClassical s (principalRows (s.dim / 2) (.classical s.kind)) X ↔ X.Simple ∧ ∃ h :
      CasselmanWallach (standardGroup_cover s) (operators X), ∀ (b : BasisAt s) (hb : Adapted
      b), ∀ x : (family s.kind).Lie s.dim, classicalDerived hb (X := X) h.toSmoothModerate (ι ℂ
      x) = 0 := by
  rw [classical_ideal_iff]
  unfold PaperClassical
  have ho := principal_dual_orbit (s.dim / 2) s.kind
  have hd := principal_orbit_dimension s
  constructor
  · rintro ⟨_, _, hs, _, h, ha⟩
    refine ⟨hs, h, fun b hb ↦ ?_⟩
    exact (signature_zero_ideal_iff ho hd (principal_weight_zero s hm)
      (classicalDerived hb (X := X) h.toSmoothModerate)).mp (ha b hb)
  · rintro ⟨hs, h, hz⟩
    refine ⟨ho, hd, hs, (fun e ↦ (hm e).elim), h, fun b hb ↦ ?_⟩
    exact (signature_zero_ideal_iff ho hd (principal_weight_zero s hm)
      (classicalDerived hb (X := X) h.toSmoothModerate)).mpr (hz b hb)

end BMSZ.Theory.Paper.JAMS.Family
