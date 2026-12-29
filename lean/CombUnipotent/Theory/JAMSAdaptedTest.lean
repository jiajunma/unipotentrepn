import CombUnipotent.Theory.JAMSChangeAction

/-! # The six classical special tests in any fixed adapted basis -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.RootDensity
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Orbit
open BMSZ.Theory.InducedUnitary
open DualPart

theorem specialClassical_at_basis {s : Signature} {b : BasisAt s} (hb : Adapted b) (xs : DualPart)
    (X : Action (standardGroup s).G) :
    SpecialClassical s xs X ↔ DualOrbit xs (Counting.root s.kind) ∧ s.dim = orbitDim xs
      (Counting.root s.kind) ∧ CasselmanWallach (standardGroup_cover s) (operators X) ∧ X.Simple
      ∧ Genuine (standardGroup s).native.defining (operators X) ∧ ∃ d : (family s.kind).U s.dim
      →ₐ[ℂ] Module.End ℂ X.V, Differentiates (classicalMatrix b) X d ∧ Killed (Neutral.values
      xs) d := by
  constructor
  · rintro ⟨ho, hdim, hcw, hs, hg, c, d, hc, hd, hk⟩
    exact ⟨ho, hdim, hcw, hs, hg, change_adapted_action hc hb hd hk⟩
  · rintro ⟨ho, hdim, hcw, hs, hg, d, hd, hk⟩
    exact ⟨ho, hdim, hcw, hs, hg, b, d, hb, hd, hk⟩

end BMSZ.Theory.Paper.JAMS.Family
