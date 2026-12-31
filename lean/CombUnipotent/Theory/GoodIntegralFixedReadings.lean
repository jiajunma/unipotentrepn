import CombUnipotent.Theory.GoodIntegralFixedData
import CombUnipotent.Theory.GoodIntegralCompactAutomatic

/-! # The induced cycle on every realization over a fixed source -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Directional WavefrontRow
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open scoped InnerProductSpace
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodDifferential GoodParabolic
open Analysis.SectionTen.Moment

variable {T : Tower} {C : Charts T} {A : Atlas T} {W : Tensors T}
  {D : LocalData} {L : Stages} {x : ℕ} {xs : DualPart}
  {b : GoodTower.Coordinates C L} {d : Components C A} {c : d.ContinuousNeg}
  {p : Paint (x :: xs)} {hd : 2 ≤ (L.obj p).sig.dim}
  (m : GoodParabolic.Base D W b c p hd) (P : m.Z.family.SiegelFactors)

variable {k : Cases (L.obj p).sig.kind (p.program (L.labels p) (L.labels p.tail) hd).orbit}
  (u : m.Z.family.Coordinates k)

/-- The reading does not depend on the chosen vector section model. -/
def ReadingsAt (X : Smooth (L.obj p.tail)) : Prop :=
  let Q := p.program (L.labels p) (L.labels p.tail) hd
  let S := L.obj p.tail
  ReadsAll (m.Z.phase k).source (momentDescent Q.orbit (S.signs.1+S.signs.2)) X.π
    (MYD.forget S.cycle) ∧
  ∀ ψ (hψ : u.frame.native.Natural ψ),
    let V := (Directional.normalized u ψ hψ.continuous).1
    (∃ Y, SmallSections m.Z X u ψ Y) ∧
    ∀ Y, SmallSections m.Z X u ψ Y →
      Nonempty (VectorSection u ψ X.π Y) ∧
      ClassicalGroup.Family.ParabolicChart m.Z X k u ψ V Y ∧
      (∃ a : Pair m.Z u X.π Y.τ,
        (model m.Z u a).SchmidVilonen ∧ (model m.Z u a).Barbasch) ∧
      let t := (m.Z.phase (picked Q)).target
      let ys := doubledOrbit (L.obj p).sig.kind Q.orbit (S.signs.1+S.signs.2)
      let c := InducedWeak (L.obj p).sig.kind Q.orbit S.signs S.cycle
      (∃ w, (assignment t ys).has Y.τ w ∧ MYD.forget w = c) ∧ ReadsAll t ys Y.τ c

set_option maxHeartbeats 2600000 in
theorem FixedCells.readings [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
    [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)] (g : FixedCells m u)
    (a : Once m (nativeFactors m u)) (z : Covers L)
    (v : (L.obj p.tail).cycles = lines (z p.tail) (SquareRoot.orbit p.tail))
    {X : Smooth (L.obj p.tail)} (hx : W.Earlier C L p.tail X) :
    ReadingsAt m u X := by
  let Q := p.program (L.labels p) (L.labels p.tail) hd
  have r := hx.series.theorem_10_9.1
  have ha := preceding (L.labels p) (L.labels p.tail) hd (z p.tail) v r
  have h := a.at_prefix m (nativeFactors m u) z (Prefix.of_earlier hx)
  refine ⟨source_readings (m.Z.phase k).source ha,fun ψ hψ ↦ ?_⟩
  refine ⟨g X hx ψ hψ, fun Y hy ↦ ?_⟩
  let N := Directional.normalized u ψ hψ.continuous
  have aY : Analytic m.Z X u ψ N.1 Y := hy.geometry hψ N.2 _ ()
  obtain ⟨w⟩ := aY.vector Q.setup Q.member r (GoodGrowth.series hx.series) hψ
  have t := (each_character m (nativeFactors m u) h ψ hψ).represented w
  have f := (with_pair Q.setup aY t).chart_of_tests hψ (automatic_scalar u ψ hψ.continuous)
  exact ⟨⟨w⟩,f,t.comparisons _ _,chart_readings m.Z Q.setup Q.member (z p.tail)
    ha r (GoodGrowth.series hx.series) ⟨k,u,ψ,hψ,f⟩⟩

end BMSZ.Theory.GoodIntegral
