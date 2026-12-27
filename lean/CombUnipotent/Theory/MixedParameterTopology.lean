import CombUnipotent.Theory.MixedParameterPullback
import CombUnipotent.Theory.SectionPair

/-! # The transported group topology and the compact integration group -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Flag
open Topology MeasureTheory
variable {T : Tower} {C : Charts T} {s : Kind} {z : Signs} {S : Stage}
  (u : Position C S s z)

/-- The same group as the catalog, equipped with the real group topology. -/
def Domain (_ : Position C S s z) := T.G s z

instance domainGroup : _root_.Group (Domain u) := inferInstanceAs (_root_.Group (T.G s z))

instance domainTopology : TopologicalSpace (Domain u) :=
  TopologicalSpace.induced u.group.symm inferInstance

def chart : S.G ≃* Domain u := u.group

theorem chart_embedding : IsEmbedding (chart u).symm :=
  ⟨⟨rfl⟩,(chart u).symm.injective⟩

theorem chart_continuous : Continuous (chart u) := by
  apply (chart_embedding u).isInducing.continuous_iff.mpr
  simp only [Function.comp_def,MulEquiv.symm_apply_apply]
  exact continuous_id

instance domainGroupTopology : IsTopologicalGroup (Domain u) :=
  (chart_embedding u).isInducing.isTopologicalGroup (chart u).symm

instance domainT2 : T2Space (Domain u) := (chart_embedding u).t2Space

def compactGroup : Subgroup (Domain u) := S.native.K.map (chart u).toMonoidHom

instance compactSpace : CompactSpace (compactGroup u) := by
  apply isCompact_iff_compactSpace.mp
  rw [compactGroup,Subgroup.coe_map]
  exact (isCompact_iff_compactSpace.mpr S.native.compact).image (chart_continuous u)

instance measurable : MeasurableSpace (compactGroup u) := borel _
instance borel_space : BorelSpace (compactGroup u) := ⟨rfl⟩

def groupQ (P : Submodule ℂ S.V) : Subgroup (Domain u) := parabolic u P

abbrev Integration (P : Submodule ℂ S.V) :=
  InducedUnitary.Decomposition (groupQ u P) (Measure.haar (G := compactGroup u))

end Flag

end BMSZ.Theory.MixedParameter
