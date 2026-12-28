import CombUnipotent.Theory.ParabolicTraceIntegration

/-! # Computing the half-density from conjugation on the radical -/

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

open InducedUnitary
namespace Factors
variable (d : Factors p)
variable [IsTopologicalGroup M] [T2Space M] [BorelSpace M]
  [LocallyCompactSpace M] [SecondCountableTopology M]
  [IsTopologicalGroup G] [T2Space G] [BorelSpace G]
  [LocallyCompactSpace G] [SecondCountableTopology G]

variable [d.dm.IsMulRightInvariant] [d.dn.IsMulRightInvariant]

omit [MeasurableSpace M] [IsTopologicalGroup M] [T2Space M] [BorelSpace M]
    [LocallyCompactSpace M] [SecondCountableTopology M] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [d.dm.IsMulRightInvariant] in
theorem twist_right (h : d.Scales) (m : M) (n : p.N) :
    d.dn.map (fun r ↦ d.twist m r * n) = (p.modulus m).toNNReal • d.dn := by
  have ht := (d.twist_continuous m).measurable
  have hr := measurePreserving_mul_right d.dn n
  rw [show (fun r ↦ d.twist m r * n) = (fun r ↦ r * n) ∘ d.twist m from rfl,
    ← Measure.map_map hr.measurable ht,h,Measure.map_smul _ hr.measurable.aemeasurable,hr.map_eq]

theorem pair_right (h : d.Scales) (m : M) (n : p.N) :
    ((d.dm.prod d.dn).map d.pair).map (fun a ↦ a*d.pair (m,n)) =
      (p.modulus m).toNNReal • (d.dm.prod d.dn).map d.pair := by
  let : LocallyCompactSpace p.N := d.radical.locallyCompactSpace
  let : SecondCountableTopology p.N := inferInstanceAs (SecondCountableTopology (p.N : Set G))
  have μ := measurePreserving_mul_right d.dm m
  have v : Measurable (fun r ↦ d.twist m r * n) :=
    ((d.twist_continuous m).mul continuous_const).measurable
  have e := Measure.map_prod_map d.dm d.dn μ.measurable v
  rw [μ.map_eq,d.twist_right h,Measure.prod_smul_right] at e
  have T := d.continuous.measurable
  have t : Measurable (Prod.map (fun l ↦ l*m) (fun r ↦ d.twist m r * n)) :=
    μ.measurable.prodMap v
  rw [← Measure.map_smul _ T.aemeasurable,e,Measure.map_map T t,
    Measure.map_map (measurable_mul_const _) T]
  congr 1
  exact funext fun z ↦ d.pair_mul z.1 m z.2 n

theorem density_pair (h : d.Scales) (m : M) (n : p.N) :
    d.integration.δ (d.pair (m,n)) = p.modulus m := by
  let : LocallyCompactSpace d.P := d.closed.locallyCompactSpace
  let : SecondCountableTopology d.P := inferInstanceAs (SecondCountableTopology (d.P : Set G))
  have := d.parabolic_haar d.dm
  have e := scalar_unique _ _ _ (d.pair_right h m n)
  rw [d.integration_apply,← e,Real.coe_toNNReal _ (p.positive m).le]

end Factors

end BMSZ.Theory.CharacterSpace.Parabolic
