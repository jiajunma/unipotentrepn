import CombUnipotent.Analysis.IntegralTenMetricChange

/-! # Uniqueness of invariant forms at each row of (3.16) -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient
  Symplectic.Two.model_poly
variable {S A : Stage} {x : ℕ}
variable {X : Smooth A}

theorem Line.unique (L : Line X) : UniqueMetric X := by
  intro b c
  let e := L.coord.symm 1
  have he : e ≠ 0 := by
    intro h
    have he' := L.coord.apply_symm_apply 1
    change L.coord e = (1:ℂ) at he'
    rw [h,map_zero] at he'
    exact zero_ne_one he'
  have hp (b : Witness X) : b.pair e (b.conjugation e) ≠ 0 := by
    intro h
    have ht := b.form.positive e he
    rw [realize_apply,h] at ht
    exact lt_irrefl _ ht
  let z := c.pair e (c.conjugation e) / b.pair e (b.conjugation e)
  have hz : c.pair e (c.conjugation e) = z * b.pair e (b.conjugation e) :=
    (div_mul_cancel₀ _ (hp b)).symm
  refine ⟨z,div_ne_zero (hp c) (hp b),fun x y ↦ ?_⟩
  have hw (x : X.E) : x = L.coord x • e := L.coord.injective (by simp [e])
  rw [hw x,hw y]
  simp only [map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul,hz]
  ring

theorem compact_right {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [T2Space K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
    (dk : Measure K) [dk.IsHaarMeasure] : dk.IsMulRightInvariant where
  map_mul_right_eq_self g := by
    have h := Measure.isMulLeftInvariant_eq_smul (dk.map (· * g)) dk
    have he := scalar_one dk (measurable_id.mul_const g) h isCompact_univ
      (Filter.univ_mem) Set.preimage_univ
    rw [h,ENNReal.coe_eq_one.mp he,one_smul]

theorem Theta.Theory.unique {T : Theta S X x} (D : T.Theory) (r : Result T.rep) :
    UniqueMetric T.rep := by
  have : CompactSpace S.native.K := S.native.compact
  have : SecondCountableTopology S.native.K :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have hc : @CompleteSpace T.rep.E (IsTopologicalAddGroup.rightUniformSpace _) :=
    QuotientAddGroup.completeSpace_right _ (differences T.Ω T.input).toAddSubgroup
  have hs (u : T.rep.E) : Continuous fun k ↦ T.rep.π (D.cat.i k)⁻¹ u :=
    (T.rep.strong u).comp D.cat.cont.inv
  have ha := admissible (dk := (Measure.haar (G := S.native.K)).inv) hc hs D.finite
  have := compact_right (Measure.haar (G := S.native.K))
  have := inversion (Measure.haar (G := S.native.K))
  rw [Measure.inv_eq_self] at ha
  intro b c
  exact Metric.proportional b.form c.form r.nonzero ha hs D.cat.separates r.simple

end InductionStep

end BMSZ.Analysis.SectionTen
