import CombUnipotent.Theory.JAMSNativeColumnLaws
import CombUnipotent.Theory.GoodOscillatorLie
import CombUnipotent.Theory.JAMSPathCategory

/-! # The native coordinates along all original paths -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.RootDensity
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Theory.GoodOscillator BMSZ.Analysis.Polar.Lie
open scoped ComplexConjugate Matrix.Norms.Operator
open BMSZ.Orbit BMSZ.Analysis.OpenCell.Compact
open BMSZ.Theory.InducedUnitary

theorem native_coordinates_group {s : Signature} (b : BasisAt s) (g : (standardGroup s).G) :
    classicalMatrix b g = nativeCoordinates b ((standardGroup s).native.represent g) := by
  change classicalMatrix b g =
    columnCoordinates b ((matrices (standardGroup s).space).symm ((standardGroup s).native.represent g))
  exact (coordinates_represent b g).symm

theorem native_coordinates_velocity {s : Signature} {b : BasisAt s} (hb : Adapted b) (x : realLie
    (standardGroup_cover s)) :
    (nativeColumn hb x).val = nativeCoordinates b x.val := by
  rfl

theorem native_velocity_lift {s : Signature} (x : realLie (standardGroup_cover s)) :
    ∃ c : ℝ → (standardGroup s).G, Direction c ∧ HasDerivAt ((standardGroup s).native.represent
      ∘ c) x.val 0 := by
  exact ⟨GoodOscillator.motion (standardGroup_cover s) x,
    GoodOscillator.direction (standardGroup_cover s) x,
    GoodOscillator.velocity (standardGroup_cover s) x⟩

theorem native_velocity_exists {s : Signature} {c : ℝ → (standardGroup s).G} (hc : Direction c) :
    ∃ x : realLie (standardGroup_cover s), HasDerivAt ((standardGroup s).native.represent ∘ c)
      x.val 0 := by
  obtain ⟨Y, hY, _⟩ := GoodDirections.existsUnique_axis (standardGroup_cover s) c hc
  refine ⟨GoodOscillator.tangentMatrix (standardGroup_cover s) Y, ?_⟩
  rw [← hY]
  exact GoodDirections.velocity (standardGroup_cover s) Y

end BMSZ.Theory.Paper.JAMS.Family
