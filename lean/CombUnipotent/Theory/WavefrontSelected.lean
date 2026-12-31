import CombUnipotent.Theory.WavefrontPlane

/-! # Every supplied native chart gives the same integral and cycle tests -/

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
Either sign and every allowed character are retained. -/
theorem selected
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
    ∀ j, ∃ L₀ Y, Section D m.Z X P.chart (P.ψ j) L₀ Y ∧
      ClassicalGroup.Family.ParabolicChart m.Z X P.k P.chart (P.ψ j) L₀ Y ∧
      ranked (m.Z.phase (picked Q)).target
        (doubledOrbit (b.stages.obj p).sig.kind Q.orbit (S.signs.1+S.signs.2)) Y.τ
        (InducedWeak (b.stages.obj p).sig.kind Q.orbit S.signs S.cycle) := by
  let d := v.registered.siegel
  let R := d.parabolic.registered.plan
  let q := m.base (u.model p) (u.model p.tail) (u.hc p.tail) h
  exact ⟨d.on_chart p hd _,Rows.ranks q P (g.rows q P (R.series p.tail))
    (b.covers p.tail) (b.cycles p.tail) (R.rep p.tail) (R.series p.tail)⟩

/-- The comparison built before recovering the parameter tests gives
the identical recursive representation on every row. -/
theorem plan_eq :
    v.planeData.siegel.parabolic.registered.plan =
      v.registered.siegel.parabolic.registered.plan := rfl

theorem integral_rows :
    v.registered.IntegralRows v.planeData.siegel.parabolic.registered.plan :=
  v.registered.integral_rows

end WavefrontRow.Plane
end BMSZ.Theory
