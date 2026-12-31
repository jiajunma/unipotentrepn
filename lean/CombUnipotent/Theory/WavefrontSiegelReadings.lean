import CombUnipotent.Theory.WavefrontSelected
import CombUnipotent.Theory.WavefrontSectionReadings
import CombUnipotent.Theory.WavefrontCanonicalPair

/-! # Open multiplicities throughout the actual Siegel plan -/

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

namespace WavefrontRow.Plane
open GoodOscillator

attribute [local instance] GoodCharacter.expanded_character GoodPrimitive.expanded_primitive

variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)]
  [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)]

  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn D)] {M : Models}
  {b : Catalog D M} {r : M.Registered} {u : LieModels b} (v : Plane b r u)

variable {x : ℕ} {xs : DualPart} (p : Paint (x :: xs)) (hd : 2 ≤ (b.stages.obj p).sig.dim)

/-- Use the supplied oscillator, inducing flag and sections throughout.
Only the underlying ranks are claimed to be invariant under twists. -/
theorem all_filtrations
    (m : GoodOscillator.Row (M.tensors r.stable) (b.coordinates r v.groups.pairs) p hd)
    (h : m.Scoped (u.model p) (u.model p.tail) (u.hc p.tail) D
      ((Catalog.category r v.groups.smooth).continuous_neg (Catalog.components r v.groups.smooth)))
    (P : m.Z.family.SiegelFactors)
    (g : FilteredSections (m.base (u.model p) (u.model p.tail) (u.hc p.tail) h) P) :
    let d := v.registered.siegel
    let R := d.parabolic.registered.plan
    let X := R.rep p.tail
    let Q := p.program (b.stages.labels p) (b.stages.labels p.tail) hd
    let S := b.stages.obj p.tail
    let q := m.base (u.model p) (u.model p.tail) (u.hc p.tail) h
    d.OnChart p hd (q.chart P (g.sections q P)) ∧
    ReadsAll (m.Z.phase P.k).source (momentDescent Q.orbit (S.signs.1+S.signs.2)) X.π
      (MYD.forget S.cycle) ∧
    ∀ j, ∃ L₀ Y, Section D m.Z X P.chart (P.ψ j) L₀ Y ∧
      ClassicalGroup.Family.ParabolicChart m.Z X P.k P.chart (P.ψ j) L₀ Y ∧
      (∃ a : Pair m.Z P.chart X.π Y.τ, model m.Z P.chart a ∈ D.parabolics ∧
        a = canonical m.Z P.chart S.cycle a.left a.right) ∧
      let t := (m.Z.phase (picked Q)).target
      let ys := doubledOrbit (b.stages.obj p).sig.kind Q.orbit (S.signs.1+S.signs.2)
      let c := InducedWeak (b.stages.obj p).sig.kind Q.orbit S.signs S.cycle
      (∃ w, (assignment t ys).has Y.τ w ∧ MYD.forget w = c) ∧ ReadsAll t ys Y.τ c := by
  let R := v.registered.siegel.parabolic.registered.plan
  let Q := p.program (b.stages.labels p) (b.stages.labels p.tail) hd
  have r := (R.series p.tail).theorem_10_9.1
  have ha := preceding (b.stages.labels p) (b.stages.labels p.tail) hd
    (b.covers p.tail) (b.cycles p.tail) r
  obtain ⟨hc,hs⟩ := v.selected p hd m h P g
  refine ⟨hc,source_readings (m.Z.phase P.k).source ha,fun j ↦ ?_⟩
  obtain ⟨L₀,Y,z,a,_⟩ := hs j
  obtain ⟨c,hc⟩ := pair z
  refine ⟨L₀,Y,z,a,⟨c,hc,pair_eq m.Z P.chart _ c hc ha r.genuine Q.member Q.setup⟩,?_⟩
  exact chart_readings m.Z Q.setup Q.member (b.covers p.tail) ha r
    (GoodGrowth.series (R.series p.tail)) ⟨P.k,P.chart,P.ψ j,P.natural j,a⟩

end WavefrontRow.Plane
end BMSZ.Theory
