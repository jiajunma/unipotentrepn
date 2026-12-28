import CombUnipotent.Theory.ParabolicTraceChart
import CombUnipotent.Theory.WavefrontGermOpenProduct
import CombUnipotent.Theory.WavefrontGermScale

/-! # Topological factorization from the algebraic Levi decomposition -/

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


/-- Pure group and measure data before choosing either the Levi or
parabolic Haar measure. The fixed measure on G is unimodular. -/
structure Factors (p : Parabolic M G) where
  P : Subgroup G
  closed : IsClosed (P : Set G)
  radical : IsClosed (p.N : Set G)
  compact : CompactSpace p.K
  cover : ∀ g : G, ∃ (a : P) (k : p.K), a.val * k.val = g
  embed : Continuous p.embed
  modular : Continuous p.modulus
  inside : ∀ (m : M) (n : p.N), p.embed m * n.val ∈ P
  unique : Function.Bijective
    (fun z : M × p.N ↦ (⟨p.embed z.1 * z.2.val,inside _ _⟩ : P))
  normal : ∀ (m : M) (n : p.N), (p.embed m)⁻¹ * n.val * p.embed m ∈ p.N
  dg : Measure G
  dk : Measure p.K
  dn : Measure p.N
  measurableK : p.measK = Subtype.instMeasurableSpace
  measurableN : p.measN = Subtype.instMeasurableSpace
  sameK : HEq p.dk dk
  sameN : HEq p.dn dn
  [haarG : dg.IsHaarMeasure]
  [inv : dg.IsInvInvariant]
  [haarK : dk.IsHaarMeasure]
  [right : dk.IsMulRightInvariant]
  [haarN : dn.IsHaarMeasure]

attribute [instance] Factors.haarG Factors.haarK Factors.inv Factors.right Factors.haarN

namespace Factors
variable (d : Factors p)

def pair (z : M × p.N) : d.P := ⟨_,d.inside z.1 z.2⟩
def staged (μ : Measure M) : Measure G :=
  (((μ.prod d.dn).map d.pair).prod d.dk).map (Iwasawa.factor d.P p.K.subtype)

variable [IsTopologicalGroup M] [IsTopologicalGroup G]

omit [MeasurableSpace M] [IsTopologicalGroup M] in
theorem continuous : Continuous d.pair :=
  ((d.embed.comp continuous_fst).mul (continuous_subtypeVal.comp continuous_snd)).subtype_mk _

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace M] [SecondCountableTopology M]

omit [MeasurableSpace M] in
theorem openMap : IsOpenMap d.pair := by
  let : LocallyCompactSpace d.P := d.closed.locallyCompactSpace
  let : LocallyCompactSpace p.N := d.radical.locallyCompactSpace
  let : SecondCountableTopology p.N := inferInstanceAs (SecondCountableTopology (p.N : Set G))
  let i : M →* d.P := p.embed.codRestrict d.P (fun m ↦ by simpa using d.inside m 1)
  let j : p.N →* d.P := Subgroup.inclusion
    (show p.N ≤ d.P from fun n hn ↦ by simpa using d.inside 1 ⟨n,hn⟩)
  have hi : Continuous i := d.embed.subtype_mk _
  have hj : Continuous j := continuous_subtypeVal.subtype_mk _
  apply open_multiply i j hi hj
  intro a
  obtain ⟨⟨m,n⟩,e⟩ := d.unique.2 a
  exact ⟨m,n,e.symm⟩

def homeo : M × p.N ≃ₜ d.P :=
  (Equiv.ofBijective d.pair d.unique).toHomeomorphOfContinuousOpen d.continuous d.openMap

include d in
omit [MeasurableSpace M] in
theorem proper : IsProperMap (fun z : M × p.N ↦ p.embed z.1 * z.2.val) :=
  d.closed.isClosedEmbedding_subtypeVal.isProperMap.comp d.homeo.isProperMap

end Factors

end BMSZ.Theory.CharacterSpace.Parabolic
