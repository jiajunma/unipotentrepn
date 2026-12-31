import CombUnipotent.Theory.GoodOscillatorOrdinary
import CombUnipotent.Theory.GoodOscillatorSections

/-! # JAMS (2.2) tested on the computed differential of the input action -/

noncomputable section

namespace BMSZ.Theory.GoodOscillator
open Analysis Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open Filter Topology
open scoped Classical InnerProductSpace

open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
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

namespace Geometric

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

  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn D)] {M : Models} {b : Catalog D M}
  {r : M.Registered} {u : LieModels b} (v : Geometric b r u)
  (k : Parameter) {Y : Action (M.G k.s k.z)} (hy : Y ∈ (M.atlas k.s k.z).cw)

omit hCharacterAction hPrimitive hNormalizedCenter hInducedSupport hClifford hRegularCharacters
  hFamilyOrder hGeometricCut hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels
  hSmoothVectors in
include v in
theorem ordinary : WeakCategory (b.realForm k) :=
  ((conditions_iff u).mpr v.groups).smooth _ _ k.valid

def input : (b.stage k).R →ₐ[ℂ] Module.End ℂ Y.V := by
  have := (v.ordinary k).poly Y hy
  have : SeparatingDual ℂ Y.V := Moment.separating
  exact (u _ _ k.valid).realization.action ((v.ordinary k).weak Y hy)

omit hCharacterAction hPrimitive hNormalizedCenter hInducedSupport hClifford hRegularCharacters
  hFamilyOrder hGeometricCut hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels
  hSmoothVectors in
theorem compatible : InductionStep.Compatible (b.stage k).dirs ((b.position k r).pull Y)
    (v.input k hy) := by
  have := (v.ordinary k).poly Y hy
  have : SeparatingDual ℂ Y.V := Moment.separating
  have he : (b.position k r).group = (b.realForm k).chart := b.sameGroup r k 0
  change InductionStep.Compatible (b.stage k).dirs
    ((InducedUnitary.operators Y).comp (b.position k r).group.toMonoidHom) (v.input k hy)
  rw [he]
  exact (u _ _ k.valid).realization.compatible ((v.ordinary k).weak Y hy) (b.realForm k).add

omit hCharacterAction hPrimitive hNormalizedCenter hInducedSupport hClifford hRegularCharacters
  hFamilyOrder hGeometricCut hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels
  hSmoothVectors in
theorem input_unique (δ : (b.stage k).R →ₐ[ℂ] Module.End ℂ Y.V)
    (h : InductionStep.Compatible (b.stage k).dirs ((b.position k r).pull Y) δ) :
    δ = v.input k hy := by
  have := (v.ordinary k).poly Y hy
  have : SeparatingDual ℂ Y.V := Moment.separating
  exact h.unique (v.compatible k hy)

set_option maxHeartbeats 1500000 in
theorem theorem_2_1 (cut : TwoSidedIdeal (b.stage k).R → Prop)
    (geo : b.Geometry r k cut) (w : Problems D k {x : M.A // b.Invariant r k cut x})
    (hs : Y.Simple) (hg : Genuine (b.stage k).native.defining ((b.position k r).pull Y))
    (c : Infinitesimal (v.input k hy) (b.stage k).center.incl ((b.stage k).center.character k.xs))
    (hh : cut (Annihilator.ideal (v.input k hy))) :
    ∃! t : Labels k.xs k.s k.z,
      ∃ W : Actual (b.position k r) k.orbit t (label k v.siegel.parabolic t) Y,
        v.siegel.Integrals W.plan ∧ Computed W ∧ UnitaryLift.Unitarizable Y :=
  v.siegel.theorem_2_1 k cut geo w hy hs hg (v.compatible k hy) c hh

end Geometric

end BMSZ.Theory.GoodOscillator
