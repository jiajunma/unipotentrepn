import CombUnipotent.Theory.WavefrontRealizations
import CombUnipotent.Theory.ActualIntegralSiegelPacket

/-! # A single registered representative suffices in the integral comparison -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.Heisenberg
open Analysis (CompletedTensor Model pureTensor)
open scoped ContDiff
open _root_.ACResult _root_.ILS Orbit.MYD
open GoodDifferential

open GoodIntegral

namespace WavefrontRow

attribute [local instance] GoodCharacter.expanded_character GoodPrimitive.expanded_primitive

variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)]
  [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)]

  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn D)] {M : Models}
  {b : Catalog D M} {r : M.Registered}
  (d : GoodSiegel.Data b r)

variable {x : ℕ} {xs : DualPart} (p : Paint (x :: xs)) (hd : 2 ≤ (b.stages.obj p).sig.dim)

theorem Realizations.on_chart
    (m : GoodParabolic.Base D (M.tensors r.stable) (b.coordinates r d.groups.pairs)
      ((Catalog.category r d.groups.smooth).continuous_neg (Catalog.components r d.groups.smooth))
      p hd)
    (P : m.Z.family.SiegelFactors) (g : Realizations m P) :
    let R := d.parabolic.registered.plan
    let X := R.rep p.tail
    let Q := p.program (b.stages.labels p) (b.stages.labels p.tail) hd
    let S := b.stages.obj p.tail
    d.OnChart p hd (m.chart P (g.sections m P)) ∧
    ReadsAll (m.Z.phase P.k).source (momentDescent Q.orbit (S.signs.1+S.signs.2)) X.π
      (MYD.forget S.cycle) ∧
    ∀ j, ∃ L Y, Analytic m.Z X P.chart (P.ψ j) L Y ∧
      Represented m.Z P.chart D X.π Y.τ ∧
      ClassicalGroup.Family.ParabolicChart m.Z X P.k P.chart (P.ψ j) L Y ∧
      (∃ a : Pair m.Z P.chart X.π Y.τ,
        (model m.Z P.chart a).SchmidVilonen ∧ (model m.Z P.chart a).Barbasch) ∧
      let t := (m.Z.phase (picked Q)).target
      let ys := doubledOrbit (b.stages.obj p).sig.kind Q.orbit (S.signs.1+S.signs.2)
      let c := InducedWeak (b.stages.obj p).sig.kind Q.orbit S.signs S.cycle
      (∃ w, (assignment t ys).has Y.τ w ∧ MYD.forget w = c) ∧ ReadsAll t ys Y.τ c := by
  let R := d.parabolic.registered.plan
  let Q := p.program (b.stages.labels p) (b.stages.labels p.tail) hd
  have hX := R.series p.tail
  have r := hX.theorem_10_9.1
  have ha := preceding (b.stages.labels p) (b.stages.labels p.tail) hd
    (b.covers p.tail) (b.cycles p.tail) r
  refine ⟨d.on_chart p hd _,source_readings (m.Z.phase P.k).source ha,fun j ↦ ?_⟩
  obtain ⟨L,Y,z,a⟩ := g (R.rep p.tail) hX j
  have ht := (g.plane m P _ hX).parameterTests.scalar j
  have h := (with_pair Q.setup z a).chart_of_tests (P.natural j) ht
  exact ⟨L,Y,z,a,h,a.comparisons _ _,chart_readings m.Z Q.setup Q.member (b.covers p.tail)
    ha r (GoodGrowth.series hX) ⟨P.k,P.chart,P.ψ j,P.natural j,h⟩⟩

end WavefrontRow
end BMSZ.Theory
