import CombUnipotent.Theory.MixedParameterPaints

/-! # The class map on the two inducing packets -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Levi
open TypeAPacket

variable {L : A.Linear} {F : Linear.Family L} (c : Linear.Segments F)

def classes : c.problem.model.U ≃ Paper.Classes (F.frame.Special (plain _) L.rows) :=
  (Paper.typeA c.atlas c.regular (plain _) L.rows).equivalence

theorem classes_apply (x : c.problem.model.U) :
    ∃ h : F.frame.Special (plain _) L.rows (c.family.rep x),
      classes c x = Quotient.mk (Paper.iso _) ⟨c.family.rep x,h⟩ :=
  ⟨(Paper.typeA c.atlas c.regular (plain _) L.rows).member x,rfl⟩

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
  {r : M.Registered} {f : Key → Bool} {k : Key}
  (q : Sections b r f k c.problem)
  (a : SmoothCategory (M.representatives r.stable) (b.charts r))
  (g : ConstructionModel (b.scopeData r) (b.charts r))
  (t : (q.family a g).Registered)
  (m : Langlands.BlockData.Models (q.family a g).ambient)
  (o : Second b r f k (scope b r))


include t m o in
/-- The linear representatives are the actual segment actions.
The normalizing character of (2.6) is used only in the metaplectic row. -/
theorem theorem_2_3 (hc : q.linear = c.family) :
    ∃ e : Paper.Classes (F.frame.Special (plain _) L.rows) ×
        Paper.Classes (b.Special r (reducedParameter k (q.fits a g))) ≃
          Paper.Classes (intrinsic b k),
      ∀ (x : c.problem.model.U) (v : residual b r k),
        ∃ (p : F.frame.Special (plain _) L.rows (c.family.rep x))
          (h : b.Special r (reducedParameter k (q.fits a g))
            (M.rep k.s (reduced k.xs k.s k.z) v.val))
          (j : intrinsic b k (M.rep k.s k.z (q.ind (x,v)))),
          e (Quotient.mk (Paper.iso _) ⟨_,p⟩,Quotient.mk (Paper.iso _) ⟨_,h⟩) =
              Quotient.mk (Paper.iso _) ⟨_,j⟩ ∧
            FromLevi k.s c.family x (M.rep k.s (reduced k.xs k.s k.z) v.val)
              (M.rep k.s k.z (q.ind (x,v))) := by
  let E := (classes c).symm.prodCongr
    (Equiv.refl (Paper.Classes (b.Special r (reducedParameter k (q.fits a g)))))
  refine ⟨E.trans (q.product a g t m o),fun x v ↦ ?_⟩
  obtain ⟨p,hp⟩ := classes_apply c x
  obtain ⟨h,j,hh⟩ := q.product_apply a g t m o x v
  refine ⟨p,h,j,?_,?_⟩
  · rw [← hp]
    exact (congrArg (fun y ↦ q.product a g t m o (y,Quotient.mk (Paper.iso _) ⟨_,h⟩))
      ((classes c).symm_apply_apply x)).trans hh
  · rw [← hc]
    exact (q.sections (x,v)).realize.1

end Levi

end BMSZ.Theory.MixedParameter
