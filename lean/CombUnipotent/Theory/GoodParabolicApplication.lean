import CombUnipotent.Theory.GoodParabolicSeries

/-! # The good-parity theorem from real parabolic models -/

noncomputable section

namespace BMSZ.Theory.GoodParabolic
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.Heisenberg
open Analysis (CompletedTensor Model pureTensor)
open scoped ContDiff
open _root_.ACResult _root_.ILS Orbit.MYD
open GoodDifferential

attribute [local instance] GoodCharacter.expanded_character GoodPrimitive.expanded_primitive

variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)]
  [hNormalizedCenter : Fact (LocalData.NormalizedCenterOn D)]
  [hInducedSupport : Fact (LocalData.InducedSupportOn D)]
  [hClifford : Fact (LocalData.CliffordOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]
  [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hVogan : Fact (LocalData.VoganOn D)] [hLinearModels : Fact (LocalData.LinearModelsOn D)] {M : Models} (b : Catalog D M)
  (r : M.Registered)

/-- The groups, their analytic category and the local parabolic data.
There is no principal-data, growth, or cycle-readings field. -/
structure Data : Prop where
  groups : Groups b
  velocity : GoodDirections.Velocities b
  topology : ∀ {xs : DualPart} (p : Paint xs), GoodGrowth.CompactTopology (b.stages.obj p)
  charts : ∀ {xs : DualPart} {x : ℕ} (p : Paint (x :: xs)) (hd : 2 ≤ (b.stages.obj p).sig.dim),
    Nonempty (Chart D (M.tensors r.stable) (b.coordinates r groups.pairs)
      ((Catalog.category r groups.smooth).continuous_neg
        (Catalog.components r groups.smooth)) p hd .fixed)

namespace Data
variable {b r} (m : Data b r) (k : Parameter)

omit hCharacterAction hPrimitive hNormalizedCenter hInducedSupport hClifford hRegularCharacters
  hFamilyOrder hGeometricCut hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels
  in
theorem families : m.groups.Families r := by
  intro xs x p h
  obtain ⟨c⟩ := m.charts p h
  exact ⟨c.family (b.covers p.tail) (b.cycles p.tail)
    (m.velocity _ _ (parameter p.tail).valid) (m.topology p.tail)⟩

include m

omit hNormalizedCenter hInducedSupport hATranslation hAFiltration hAFamilies hACartans hVogan
  hLinearModels hRegularCharacters hFamilyOrder hGeometricCut in
theorem row (w : b.Wall r k) : Paper.Row (GoodPrimitive.Data.scope b r)
    (b.Special r k) (Construction.count k.xs k.s k.z) :=
  m.groups.row m.families k w

theorem classification (w : b.Wall r k) :
    let u := m.groups.rows m.families
    Function.Bijective (fun t : Labels k.xs k.s k.z ↦
      Quotient.mk (Paper.iso (b.Special r k)) ⟨M.rep k.s k.z (u.label k t),(u.member k t).1⟩) ∧
    ∀ Y, b.Special r k Y → UnitaryLift.Unitarizable Y :=
  (m.groups.rows m.families).classification k w

theorem unitary (cut : TwoSidedIdeal (b.stage k).R → Prop)
    (geo : b.Geometry r k cut) (w : Problems D k {x : M.A // b.Invariant r k cut x})
    {Y : Action (M.G k.s k.z)} (hy : Y ∈ (M.atlas k.s k.z).cw) (hs : Y.Simple)
    (hg : Genuine (b.stage k).native.defining ((b.position k r).pull Y))
    {δ : (b.stage k).R →ₐ[ℂ] Module.End ℂ Y.V}
    (e : InductionStep.Compatible (b.stage k).dirs ((b.position k r).pull Y) δ)
    (c : Infinitesimal δ (b.stage k).center.incl ((b.stage k).center.character k.xs))
    (hh : cut (Annihilator.ideal δ)) :
    UnitaryLift.Unitarizable Y :=
  m.groups.unitary m.families k cut geo w hy hs hg e c hh

end Data

end BMSZ.Theory.GoodParabolic
