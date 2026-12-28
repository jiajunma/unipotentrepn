import CombUnipotent.Theory.MixedParameterPlaneCover
import CombUnipotent.Theory.InducedUnitaryHaar

/-! # Haar measure and the compact Jacobian on the transported real group -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Flag
open Topology MeasureTheory
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact

variable {T : Tower} {C : Charts T} {s : Kind} {z : Signs} {S : Stage}
  (u : Position C S s z) {P : Submodule ℂ S.V}

def homeo : Domain u ≃ₜ S.G :=
  ⟨(chart u).symm.toEquiv,(chart_embedding u).continuous,chart_continuous u⟩

instance locallyCompact : LocallyCompactSpace (Domain u) := by
  let _ := ClassicalGroup.locally S.toClassicalGroup
  exact (homeo u).isClosedEmbedding.locallyCompactSpace

instance countableTopology : SecondCountableTopology (Domain u) :=
  (chart_embedding u).secondCountableTopology

instance domainMeasurable : MeasurableSpace (Domain u) := borel _
instance domainBorel : BorelSpace (Domain u) := ⟨rfl⟩

def measure : Measure (Domain u) := S.dg.map (chart u)

instance haar : (measure u).IsHaarMeasure :=
  (chart u).isHaarMeasure_map S.dg (chart_continuous u) (chart_embedding u).continuous

instance right : (measure u).IsMulRightInvariant := by
  have hr := S.toClassicalGroup.right
  constructor
  intro x
  obtain ⟨a,rfl⟩ := (chart u).surjective x
  have h := (chart_continuous u).measurable
  unfold measure
  rw [Measure.map_map (measurable_mul_const _) h]
  have e : (fun y ↦ y * chart u a) ∘ chart u = chart u ∘ (fun y ↦ y * a) := by
    ext y
    exact (map_mul (chart u) y a).symm
  rw [e,← Measure.map_map h (measurable_mul_const _),map_mul_right_eq_self]

theorem compactRight :
    (Measure.haar (G := compactGroup u)).IsMulRightInvariant := by
  let : SecondCountableTopology (compactGroup u) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  exact InductionStep.compact_right _

def integral (hp : Isotropic S.space P) : Integration u P := by
  let _ := compactRight u
  exact InducedUnitary.ofHaar (groupQ_closed u P) (groupQ_cover u hp)
    (Measure.haar (G := compactGroup u)) (measure u)

theorem integral_modulus (hp : Isotropic S.space P) (a : groupQ u P) :
    letI : LocallyCompactSpace (groupQ u P) := (groupQ_closed u P).locallyCompactSpace
    (integral u hp).δ a = (Measure.modularCharacter a : ℝ) := by
  let _ := compactRight u
  exact InducedUnitary.ofHaar_modulus (groupQ_closed u P) (groupQ_cover u hp)
    (Measure.haar (G := compactGroup u)) (measure u) a

end Flag
end BMSZ.Theory.MixedParameter
