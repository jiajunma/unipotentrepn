import CombUnipotent.Theory.WavefrontData
import CombUnipotent.Theory.ActualIntegralSiegelPacket

/-! # The induced ranks and the two integrals on the same chart -/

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

namespace WavefrontRow.Data

attribute [local instance] GoodCharacter.expanded_character GoodPrimitive.expanded_primitive

variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)]
  [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)]

  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn D)] {M : Models}
  {b : Catalog D M} {r : M.Registered} (d : Data b r)

variable {x : ℕ} {xs : DualPart} (p : Paint (x :: xs)) (hd : 2 ≤ (b.stages.obj p).sig.dim)

/-- Keep the same chart, inducing character, section action and strict
predecessor in the induction formula and the double integral. -/
def OnRow : Prop :=
  let R := d.siegel.parabolic.registered.plan
  let X := R.rep p.tail
  let Q := p.program (b.stages.labels p) (b.stages.labels p.tail) hd
  let S := b.stages.obj p.tail
  ∃ (m : GoodParabolic.Base D (M.tensors r.stable) (b.coordinates r d.groups.pairs)
    ((Catalog.category r d.groups.smooth).continuous_neg
      (Catalog.components r d.groups.smooth)) p hd)
    (P : m.Z.family.SiegelFactors) (g : Rows m P),
    d.siegel.OnChart p hd (m.chart P ((Rows.localSections m P g).sections m P)) ∧
    ∀ j, ∃ L₀ Y, Section D m.Z X P.chart (P.ψ j) L₀ Y ∧
      ClassicalGroup.Family.ParabolicChart m.Z X P.k P.chart (P.ψ j) L₀ Y ∧
      ranked (m.Z.phase (picked Q)).target
        (doubledOrbit (b.stages.obj p).sig.kind Q.orbit (S.signs.1+S.signs.2)) Y.τ
        (InducedWeak (b.stages.obj p).sig.kind Q.orbit S.signs S.cycle)

theorem on_row : d.OnRow p hd := by
  obtain ⟨m,P,g⟩ := d.charts p hd
  let R := d.siegel.parabolic.registered.plan
  refine ⟨m,P,g,d.siegel.on_chart p hd _,?_⟩
  exact Rows.ranks m P g (b.covers p.tail) (b.cycles p.tail) (R.rep p.tail) (R.series p.tail)

end WavefrontRow.Data
end BMSZ.Theory
