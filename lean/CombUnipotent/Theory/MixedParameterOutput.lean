import CombUnipotent.Theory.MixedParameterRepresentatives

/-! # The original section labels give the class bijection -/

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
include t m

/-- The ambient induction label is itself an irreducible label.
No new representative is selected after proving irreducibility. -/
theorem identified :
    ∃ e : L.model.U × residual b r k ≃ (charts b r f).Unip k.xs k.s k.z,
      ∀ x, (e x).val = q.ind x := by
  obtain ⟨e,_,_,he⟩ := q.theorem_2_3 a g t m
  refine ⟨e,fun x ↦ ?_⟩
  have hi := (e x).property.irr
  have hm := (he x).2.1
  exact (GoodTower.paper (M.representatives r.stable) k.s k.z).separate _ _ hi
    ⟨q.cw x,TypeAPacket.matched_simple hm.some hi.2⟩ hm

theorem member (x : L.model.U × residual b r k) :
    (charts b r f).Belongs k.xs k.s k.z (q.ind x) := by
  obtain ⟨e,h⟩ := q.identified a g t m
  rw [← h x]
  exact (e x).property

def output (x : L.model.U × residual b r k) : (charts b r f).Unip k.xs k.s k.z :=
  ⟨q.ind x,q.member a g t m x⟩

theorem bijective : Function.Bijective (q.output a g t m) := by
  obtain ⟨e,h⟩ := q.identified a g t m
  have he : q.output a g t m = e := funext fun x ↦ Subtype.ext (h x).symm
  rw [he]
  exact e.bijective

variable (o : Second b r f k (scope b r))

def induced : L.model.U × residual b r k ≃ Paper.Classes (intrinsic b k) :=
  (Equiv.ofBijective _ (q.bijective a g t m)).trans (equivalence b r f k a o)

theorem induced_apply (x : L.model.U × residual b r k) :
    ∃ h : intrinsic b k (M.rep k.s k.z (q.ind x)),
      q.induced a g t m o x = Quotient.mk (Paper.iso _) ⟨M.rep k.s k.z (q.ind x),h⟩ :=
  compare b r f k a o (q.output a g t m x)

include o in
theorem actual :
    Finite (Paper.Classes (intrinsic b k)) ∧
    Nat.card (Paper.Classes (intrinsic b k)) = Construction.count k.xs k.s k.z ∧
    ∀ X, intrinsic b k X → UnitaryLift.Unitarizable X := by
  rw [← special_eq b k r f]
  exact q.conclusions a g t m o

end Sections

end BMSZ.Theory.MixedParameter
