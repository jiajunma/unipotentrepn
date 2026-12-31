import CombUnipotent.Theory.GoodIntegralFixedReadings

/-! # The same flag for the packet integral and all wavefront comparisons -/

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

set_option maxHeartbeats 2600000 in
def FixedFlags : Prop :=
  ∀ {x : ℕ} {xs : DualPart} (p : Paint (x :: xs)) (hd : 2 ≤ (b.stages.obj p).sig.dim),
    ∃ (m : GoodParabolic.Base D (M.tensors r.stable) (b.coordinates r d.groups.pairs)
          ((Catalog.category r d.groups.smooth).continuous_neg (Catalog.components r d.groups.smooth))
          p hd)
      (k : _) (u : m.Z.family.Coordinates k)
      (g : FixedCells m u) (a : Once m (nativeFactors m u)),
      d.OnChart p hd (Compared.fixed_chart m u g a (fun p ↦ b.covers p)) ∧
      ReadingsAt m u (d.parabolic.registered.plan.rep p.tail)

open GoodOscillator
namespace FixedData
variable {t : LieModels b} (v : FixedData b r t)

set_option maxHeartbeats 2600000 in
theorem all_flags : FixedFlags v.siegel := by
  intro x xs p hd
  obtain ⟨m,h,k,u,a⟩ := v.charts p hd
  let w := m.base (t.model p) (t.model p.tail) (t.hc p.tail) h
  have g := fixed_cells w u
  refine ⟨w,k,u,g,a,v.siegel.on_chart p hd _,?_⟩
  apply FixedCells.readings w u g a (fun p ↦ b.covers p) (b.cycles p.tail)
  exact Tensors.earlier (D := GoodCharacter.expanded (GoodPrimitive.expanded D))
    (v.siegel.parabolic.registered.plan.history p.tail)

end FixedData

end GoodIntegral
end BMSZ.Theory
