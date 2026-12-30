import CombUnipotent.Theory.JAMSPrincipalUnitary
import CombUnipotent.Theory.JAMSNativeScalar

/-! # A member of every principal packet and the remaining unitarity cases -/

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
open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.OrdinaryPair (scalar)

theorem principal_scalar_special (s : Signature) (hm : s.kind ≠ .M) :
    SpecialClassical s (principalRows (s.dim / 2) (.classical s.kind)) (scalar (standardGroup
      s)) := by
  exact (principal_path_iff s hm _).mpr (native_scalar_example s)

theorem classical_iff_remaining_orbits :
    ClassicalStatement ↔ ∀ (s : Signature), 0 < s.rank → ∀ (xs : DualPart) (X : Action
      (standardGroup s).G), (s.kind = .M ∨ xs ≠ principalRows (s.dim / 2) (.classical s.kind)) →
      SpecialClassical s xs X → Unitarizable X := by
  rw [classical_iff_positive_rank]
  constructor
  · intro h s hr xs X _ hX
    exact h s hr xs X hX
  · intro h s hr xs X hX
    by_cases hm : s.kind = .M
    · exact h s hr xs X (Or.inl hm) hX
    · by_cases he : xs = principalRows (s.dim / 2) (.classical s.kind)
      · subst xs
        exact principal_classical_unitary s hm X hX
      · exact h s hr xs X (Or.inr he) hX

end BMSZ.Theory.Paper.JAMS.Family
