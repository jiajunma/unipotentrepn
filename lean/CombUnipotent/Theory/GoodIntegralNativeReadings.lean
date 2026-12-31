import CombUnipotent.Theory.GoodIntegralOpenData
import CombUnipotent.Theory.GoodIntegralCompactAutomatic

/-! # Actual integral and all cycle readings on the constructed principal sections -/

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

namespace GoodIntegral
open Directional WavefrontRow

attribute [local instance] GoodCharacter.expanded_character GoodPrimitive.expanded_primitive

variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)]
  [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)]

  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn D)] {M : Models}
  {b : Catalog D M} {r : M.Registered}
  (d : GoodSiegel.Data b r)

variable {x : ℕ} {xs : DualPart} (p : Paint (x :: xs)) (hd : 2 ≤ (b.stages.obj p).sig.dim)

set_option maxHeartbeats 2600000 in
/-- All comparisons on the canonical scalar model and on every admissible
small-group realization, at one fixed flag. -/
def OnFlag
    (m : GoodParabolic.Base D (M.tensors r.stable) (b.coordinates r d.groups.pairs)
      ((Catalog.category r d.groups.smooth).continuous_neg (Catalog.components r d.groups.smooth))
      p hd)
    {k : Cases (b.stages.obj p).sig.kind
      (p.program (b.stages.labels p) (b.stages.labels p.tail) hd).orbit}
    (u : m.Z.family.Coordinates k)
    (g : OpenCells m u) (a : Representatives m (nativeFactors m u)) : Prop :=
    let R := d.parabolic.registered.plan
    let X := R.rep p.tail
    let Q := p.program (b.stages.labels p) (b.stages.labels p.tail) hd
    let S := b.stages.obj p.tail
    d.OnChart p hd (Compared.chart m u (g.native m u a)) ∧
    ReadsAll (m.Z.phase k).source (momentDescent Q.orbit (S.signs.1+S.signs.2)) X.π
      (MYD.forget S.cycle) ∧
    ∀ ψ (hψ : u.frame.native.Natural ψ),
      let L := (Directional.normalized u ψ hψ.continuous).1
      (∃ Y, SmallSections m.Z X u ψ Y) ∧
      ∀ Y, SmallSections m.Z X u ψ Y →
        Nonempty (VectorSection u ψ X.π Y) ∧
        ClassicalGroup.Family.ParabolicChart m.Z X k u ψ L Y ∧
        (∃ a : Pair m.Z u X.π Y.τ,
          (model m.Z u a).SchmidVilonen ∧ (model m.Z u a).Barbasch) ∧
        let t := (m.Z.phase (picked Q)).target
        let ys := doubledOrbit (b.stages.obj p).sig.kind Q.orbit (S.signs.1+S.signs.2)
        let c := InducedWeak (b.stages.obj p).sig.kind Q.orbit S.signs S.cycle
        (∃ w, (assignment t ys).has Y.τ w ∧ MYD.forget w = c) ∧ ReadsAll t ys Y.τ c

set_option maxHeartbeats 2600000 in
theorem Compared.on_chart
    (m : GoodParabolic.Base D (M.tensors r.stable) (b.coordinates r d.groups.pairs)
      ((Catalog.category r d.groups.smooth).continuous_neg (Catalog.components r d.groups.smooth))
      p hd)
    {k : Cases (b.stages.obj p).sig.kind
      (p.program (b.stages.labels p) (b.stages.labels p.tail) hd).orbit}
    (u : m.Z.family.Coordinates k)
    (g : OpenCells m u) (a : Representatives m (nativeFactors m u)) :
    OnFlag d p hd m u g a := by
  let R := d.parabolic.registered.plan
  let Q := p.program (b.stages.labels p) (b.stages.labels p.tail) hd
  let X := R.rep p.tail
  have hX := R.series p.tail
  have r := hX.theorem_10_9.1
  have ha := preceding (b.stages.labels p) (b.stages.labels p.tail) hd
    (b.covers p.tail) (b.cycles p.tail) r
  refine ⟨d.on_chart p hd _,source_readings (m.Z.phase k).source ha,fun ψ hψ ↦ ?_⟩
  refine ⟨g X hX ψ hψ, fun Y hy ↦ ?_⟩
  let N := Directional.normalized u ψ hψ.continuous
  have z : Analytic m.Z X u ψ N.1 Y := hy.geometry hψ N.2 _ ()
  obtain ⟨w⟩ := z.vector Q.setup Q.member r (GoodGrowth.series hX) hψ
  have v : WavefrontRow.Representative m.Z u D X ψ := by
    obtain ⟨j,hj,_⟩ := SiegelCharacter.complete (nativeFactors m u) (φ := ψ) hψ
    rw [← hj]
    exact a X hX j
  have t := v.represented w
  have h := (with_pair Q.setup z t).chart_of_tests hψ (automatic_scalar u ψ hψ.continuous)
  exact ⟨⟨w⟩,h,t.comparisons _ _,chart_readings m.Z Q.setup Q.member (b.covers p.tail)
    ha r (GoodGrowth.series hX) ⟨k,u,ψ,hψ,h⟩⟩

end GoodIntegral
end BMSZ.Theory
