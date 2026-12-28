import CombUnipotent.Theory.WavefrontColumnLocal
import CombUnipotent.Theory.WavefrontGermTraceScope

/-! # A single character model with the topology required for local integrability -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
open MeasureTheory Filter Topology
open scoped Classical NNReal ENNReal

/-- The topology is needed to state local integrability of the character. -/
structure CharacterModel extends NuclearModel where
  [top : TopologicalSpace G]

attribute [instance] CharacterModel.top

def CharacterModel.Valid (Q : CharacterModel) : Prop :=
  Regular Q.μ Q.D Q.π ∧ FiniteRule Q.μ Q.D Q.π

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
