import CombUnipotent.Theory.GoodSiegelIntegrals

/-! # The fixed group Haar realization and its comparison at every noninitial row -/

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

namespace GoodSiegel.Data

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
  [hVogan : Fact (LocalData.VoganOn D)] [hLinearModels : Fact (LocalData.LinearModelsOn D)]

  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn D)] {M : Models}
  {b : Catalog D M} {r : M.Registered}
  (m : Data b r) (k : Parameter)

/-- All rows, including the terminal low-dimensional lifts, have the
claimed integral quotient. The comparison via Lemma 7.9 uses the rows
of defining dimension at least two. -/
def Integrals (L : LiftPlan) : Prop :=
  L = m.parabolic.registered.plan ∧
  ∀ {x : ℕ} {xs : DualPart} (p : Paint (x :: xs)),
    (∀ v : Witness (L.rep p.tail), Nonempty ((L.next p).Integral v) ∧
      ∀ I : (L.next p).Integral v, (L.next p).Identifies I) ∧
    ∀ hd : 2 ≤ (b.stages.obj p).sig.dim, m.Doubled p hd

omit hNormalizedCenter hInducedSupport hClifford hRegularCharacters hFamilyOrder hGeometricCut
  hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels in
theorem integrals : m.Integrals m.parabolic.registered.plan :=
  ⟨rfl,fun p ↦ ⟨m.every_row p,m.doubled p⟩⟩

set_option maxHeartbeats 1500000 in
/-- JAMS Theorem 2.1 on the good-parity catalog, with the continuous
positive form computed by the very same sequence of integrals. -/
theorem theorem_2_1
    (cut : TwoSidedIdeal (b.stage k).R → Prop)
    (geo : b.Geometry r k cut) (w : Problems D k {x : M.A // b.Invariant r k cut x})
    {Y : Action (M.G k.s k.z)} (hy : Y ∈ (M.atlas k.s k.z).cw) (hs : Y.Simple)
    (hg : Genuine (b.stage k).native.defining ((b.position k r).pull Y))
    {δ : (b.stage k).R →ₐ[ℂ] Module.End ℂ Y.V}
    (e : InductionStep.Compatible (b.stage k).dirs ((b.position k r).pull Y) δ)
    (c : Infinitesimal δ (b.stage k).center.incl ((b.stage k).center.character k.xs))
    (hh : cut (Annihilator.ideal δ)) :
    ∃! t : Labels k.xs k.s k.z,
      ∃ W : Actual (b.position k r) k.orbit t (label k m.parabolic t) Y,
        m.Integrals W.plan ∧ Computed W ∧ UnitaryLift.Unitarizable Y := by
  have hY := (b.special_iff r k cut geo hy hs hg e
    (Catalog.category r m.groups.smooth)).mpr ⟨c,hh⟩
  obtain ⟨t,⟨W,hW,hc⟩,hu⟩ := m.fixed k (b.wall r k cut geo w) hY
  refine ⟨t,⟨W,hW.symm ▸ m.integrals,hc,W.unitary⟩,?_⟩
  rintro t' ⟨V,hV,hc',_⟩
  exact hu t' ⟨V,hV.1,hc'⟩

end GoodSiegel.Data

end BMSZ.Theory
