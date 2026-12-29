import CombUnipotent.Theory.JAMSPacket
import CombUnipotent.Analysis.NativeRallisFull

/-! # The simple scalar action in the original smooth category -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.RootDensity
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Theory BMSZ.Theory.InducedUnitary
open BMSZ.Orbit
open BMSZ.Analysis.OpenCell.Compact
open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.OrdinaryPair (scalar scalar_simple)

theorem native_scalar_example (s : Signature) :
    (scalar (standardGroup s)).Simple ∧ CasselmanWallach (standardGroup_cover s) (operators
      (scalar (standardGroup s))) ∧ ∀ c : ℝ → (standardGroup s).G, Direction c → ∀ t : ℝ,
      (scalar (standardGroup s)).act (c t) = 1 := by exact ⟨scalar_simple (standardGroup s), scalar_cw (standardGroup_cover s), fun _ _ _ ↦ rfl⟩

end BMSZ.Theory.Paper.JAMS.Family
