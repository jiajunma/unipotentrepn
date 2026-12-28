import CombUnipotent.Theory.ParabolicTraceIntegrate

/-! # Constructing the normalized Haar chart without prescribed integration formulas -/

noncomputable section

namespace BMSZ.Theory.CharacterSpace.Parabolic
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.Positive
open WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology
open scoped Classical

variable {M G : Type} [Group M] [Group G]
  [TopologicalSpace M]
  [MeasurableSpace M]
  [TopologicalSpace G]
  [MeasurableSpace G]
  {p : Parabolic M G}

namespace Factors
variable (d : Factors p)
variable [IsTopologicalGroup M] [T2Space M] [BorelSpace M]
  [LocallyCompactSpace M] [SecondCountableTopology M]
  [IsTopologicalGroup G] [T2Space G] [BorelSpace G]
  [LocallyCompactSpace G] [SecondCountableTopology G]

/-- The Levi measure normalized by the fixed ambient measure. -/
def dm : Measure M := d.normalized.choose

theorem dm_haar : d.dm.IsHaarMeasure :=
  d.normalized.choose_spec.1

theorem dm_normalized : d.staged d.dm = d.dg :=
  d.normalized.choose_spec.2

attribute [instance] dm_haar

def chart : Chart p where
  dm := d.dm
  dg := d.dg
  dk := d.dk
  dn := d.dn
  measurableK := d.measurableK
  measurableN := d.measurableN
  sameK := d.sameK
  sameN := d.sameN
  P := d.P
  closed := d.closed
  radical := d.radical
  compact := d.compact
  cover := d.cover
  embed := d.embed
  modular := d.modular
  proper := d.proper
  inside := d.inside
  dp := (d.dm.prod d.dn).map d.pair
  haarP := d.parabolic_haar d.dm
  split := d.split_integral d.dm
  decompose := d.decompose d.dm_normalized

theorem chart_measures : d.chart.dg = d.dg ∧ d.chart.dm = d.dm ∧
    d.chart.dn = d.dn ∧ d.chart.dk = d.dk ∧
    HEq d.chart.dp ((d.dm.prod d.dn).map d.pair) := ⟨rfl,rfl,rfl,rfl,HEq.rfl⟩

end Factors

end BMSZ.Theory.CharacterSpace.Parabolic
