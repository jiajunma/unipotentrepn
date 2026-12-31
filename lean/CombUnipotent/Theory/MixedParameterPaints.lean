import CombUnipotent.Theory.MixedParameterResidual

/-! # The full parameter in Theorem 2.3 on the original representatives -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Sections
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
  [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)]
  [hNormalizedTrace : Fact (LocalData.NormalizedTraceOn D)] {M : Models} {b : Catalog D M}
  {r : M.Registered} {f : Key → Bool} {k : Key} {L : A.Linear}
  (q : Sections b r f k L)
  (a : SmoothCategory (M.representatives r.stable) (b.charts r))
  (g : ConstructionModel (b.scopeData r) (b.charts r))
  (t : (q.family a g).Registered)
  (m : Langlands.BlockData.Models (q.family a g).ambient)
variable (o : Second b r f k (scope b r))

/-- The index is computed from the original good lift and the inverse
of the linear labelling. It does not involve a proof of exhaustivity
on the full group. -/
def label (x : Paints k) : M.A :=
  q.ind (q.bad.gl.symm x.1,g.lift k.orbit.good (reduced k.xs k.s k.z) x.2)

omit hNormalizedCenter hInducedSupport hClifford hRegularCharacters hFamilyOrder hGeometricCut
  hLinearModels hCharacterIndependent hCharacterAdditive hNormalizedTrace in
theorem normalized (x : Paints k) :
    FromLevi k.s q.linear (q.bad.gl.symm x.1)
      (M.rep k.s (reduced k.xs k.s k.z)
        (g.lift k.orbit.good (reduced k.xs k.s k.z) x.2).val) (M.rep k.s k.z (q.label g x)) :=
  (q.sections (q.bad.gl.symm x.1,g.lift k.orbit.good (reduced k.xs k.s k.z) x.2)).realize.1

def paints : Paints k ≃ Paper.Classes (intrinsic b k) :=
  (q.bad.gl.symm.prodCongr (q.smaller a g t m)).trans (q.induced a g t m o)

theorem paints_apply (x : Paints k) :
    ∃ h : intrinsic b k (M.rep k.s k.z (q.label g x)),
      q.paints a g t m o x = Quotient.mk (Paper.iso _) ⟨M.rep k.s k.z (q.label g x),h⟩ :=
  q.induced_apply a g t m o (q.bad.gl.symm x.1,q.smaller a g t m x.2)

include t m o in
theorem label_injective : Function.Injective (q.label g) := by
  intro x y h
  apply (q.paints a g t m o).injective
  obtain ⟨_,hx⟩ := q.paints_apply a g t m o x
  obtain ⟨_,hy⟩ := q.paints_apply a g t m o y
  rw [hx,hy]
  exact congrArg (Quotient.mk (Paper.iso _)) (Subtype.ext (congrArg (M.rep k.s k.z) h))


def product :
    L.model.U × Paper.Classes (b.Special r (reducedParameter k (q.fits a g))) ≃
      Paper.Classes (intrinsic b k) :=
  ((Equiv.refl _).prodCongr
    (b.equivalence r (reducedParameter k (q.fits a g)) a).symm).trans (q.induced a g t m o)

theorem product_apply (x : L.model.U) (v : residual b r k) :
    ∃ (h : b.Special r (reducedParameter k (q.fits a g))
        (M.rep k.s (reduced k.xs k.s k.z) v.val))
      (j : intrinsic b k (M.rep k.s k.z (q.ind (x,v)))),
      q.product a g t m o (x,Quotient.mk (Paper.iso _) ⟨_,h⟩) =
        Quotient.mk (Paper.iso _) ⟨_,j⟩ := by
  obtain ⟨h,e⟩ := b.compare r (reducedParameter k (q.fits a g)) a v
  obtain ⟨j,u⟩ := q.induced_apply a g t m o (x,v)
  refine ⟨h,j,?_⟩
  refine (congrArg (fun y ↦ q.product a g t m o (x,y)) e.symm).trans ?_
  exact (congrArg (fun y ↦ q.induced a g t m o (x,y))
    ((b.equivalence r (reducedParameter k (q.fits a g)) a).symm_apply_apply v)).trans u

end Sections

end BMSZ.Theory.MixedParameter
