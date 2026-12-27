import CombUnipotent.Theory.MixedParameterLinearUnits

/-! # Haar measure on the real and quaternionic compact matrix groups -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Segment
open MeasureTheory
open GoodUnitary (Slots)

def K (q : Bool) (xs : DualPart) : Subgroup (GLUnitary.Group q xs) :=
  match q with
  | false => (embed (Slots xs) ℝ).range
  | true => (embed (Slots (GLUnitary.quaternionBlocks xs)) (Quaternion ℝ)).range

variable (q : Bool) (xs : DualPart)

instance compact : CompactSpace (K q xs) := by
  cases q
  · exact compact_range _ _ compact_real
  · exact compact_range _ _ compact_quaternion

instance top : IsTopologicalGroup (GLUnitary.Group q xs) := by
  cases q <;> unfold GLUnitary.Group <;> infer_instance

instance hausdorff : T2Space (GLUnitary.Group q xs) := by
  cases q <;> unfold GLUnitary.Group <;> infer_instance

instance measurable : MeasurableSpace (K q xs) := borel _
instance borel_space : BorelSpace (K q xs) := ⟨rfl⟩

abbrev Integration := InducedUnitary.Decomposition (GLUnitary.parabolic q xs)
  (Measure.haar (G := K q xs))

end Segment

end BMSZ.Theory.MixedParameter
