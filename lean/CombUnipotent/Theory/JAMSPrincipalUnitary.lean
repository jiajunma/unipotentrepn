import CombUnipotent.Theory.JAMSPrincipalCriterion
import CombUnipotent.Theory.JAMSTrivialDerived
import CombUnipotent.Theory.JAMSNativeZeroUnitary

/-! # The original one-parameter operators and an invariant positive form -/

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

theorem principal_classical_unitary (s : Signature) (hm : s.kind ≠ .M) (X : Action (standardGroup
    s).G) (H : SpecialClassical s (principalRows (s.dim / 2) (.classical s.kind)) X) :
    Unitarizable X := by
  obtain ⟨hs, h, hz⟩ := (principal_special_iff s hm X).mp H
  obtain ⟨b, hb⟩ := adapted_exists s
  exact native_zero_unitary hb (X := X) h.toSmoothModerate (hz b hb) hs

theorem principal_path_iff (s : Signature) (hm : s.kind ≠ .M) (X : Action (standardGroup s).G) :
    SpecialClassical s (principalRows (s.dim / 2) (.classical s.kind)) X ↔ X.Simple ∧
      CasselmanWallach (standardGroup_cover s) (operators X) ∧ ∀ c : ℝ → (standardGroup s).G,
      Direction c → ∀ t : ℝ, X.act (c t) = 1 := by
  rw [principal_special_iff s hm X]
  constructor
  · rintro ⟨hs, ⟨h, hz⟩⟩
    obtain ⟨b, hb⟩ := adapted_exists s
    exact ⟨hs, h, native_zero_direction hb (X := X) h.toSmoothModerate (hz b hb)⟩
  · rintro ⟨hs, h, ht⟩
    exact ⟨hs, ⟨h, fun b hb ↦ native_trivial_zero hb (X := X) h.toSmoothModerate ht⟩⟩

end BMSZ.Theory.Paper.JAMS.Family
