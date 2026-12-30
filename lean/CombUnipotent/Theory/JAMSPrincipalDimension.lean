import CombUnipotent.Theory.JAMSPrincipalOrbit

/-! # The defining size for each principal dual partition -/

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

theorem principal_orbit_dimension (s : Signature) :
    s.dim = orbitDim (principalRows (s.dim / 2) (.classical s.kind)) (Counting.root s.kind) := by
  have hv := s.valid
  cases e : s.kind <;>
    simp [e, Signature.dim, BMSZ.Analysis.RootDensity.Valid, Counting.root,
      orbitDim, principal_size, BMSZ.Counting.DualGroup.dimension] at hv ⊢ <;>
    omega

end BMSZ.Theory.Paper.JAMS.Family
