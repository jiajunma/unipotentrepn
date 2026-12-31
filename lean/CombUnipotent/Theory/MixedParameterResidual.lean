import CombUnipotent.Theory.MixedParameterOutput
import CombUnipotent.Theory.GoodParameterRealized

/-! # The original good labels on the residual real form -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

abbrev Smaller (k : Key) :=
  Labels (good k.xs k.s) k.s (reduced k.xs k.s k.z)

abbrev Paints (k : Key) := Bad.PAP (badDiagram k.orbit) k.s × Smaller k

def reducedParameter (k : Key) (h : Fits k.xs k.s k.z) : Parameter :=
  ⟨_,_,_,k.orbit.good,reduced_form k.orbit k.form h⟩

theorem full_transfer {D : LocalData} {U V : Type} {xs : DualPart} {s : Kind} {z : Signs}
    (h : Full D U xs s z) (e : U ≃ V) : Full D V xs s z := by
  unfold Full at h ⊢
  split at h
  · rename_i ht
    rw [ite_eq_left ht]
    obtain ⟨P,hP,⟨i⟩,hx,hs,hz,ho⟩ := h
    exact ⟨P,hP,⟨e.symm.trans i⟩,hx,hs,hz,ho⟩
  rename_i ht
  rw [ite_eq_right ht]
  obtain ⟨R,hR,⟨i⟩,hc⟩ := h
  exact ⟨R,hR,⟨e.symm.trans i⟩,hc⟩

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
  [hVogan : Fact (LocalData.VoganOn D)]
  [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)]
  [hNormalizedTrace : Fact (LocalData.NormalizedTraceOn D)] {M : Models} {b : Catalog D M}
  {r : M.Registered} {f : Key → Bool} {k : Key} {L : A.Linear}
  (q : Sections b r f k L)
  (a : SmoothCategory (M.representatives r.stable) (b.charts r))
  (g : ConstructionModel (b.scopeData r) (b.charts r))
  (t : (q.family a g).Registered)
  (m : Langlands.BlockData.Models (q.family a g).ambient)
attribute [local instance] extended_character

include t m

/-- The comparison already contains the smaller counting problem.
After returning to the original chart no extra wall data are needed. -/
theorem smaller_full :
    Full (b.scopeData r) (residual b r k) (good k.xs k.s) k.s (reduced k.xs k.s k.z) := by
  have h := ((m.comparison t).reduce (construction b r f g) ((q.family a g).tested t)).residual
  exact full_transfer (D := b.scopeData r) h (residual_classes b r f k)

def smaller : Smaller k ≃ residual b r k :=
  Equiv.ofBijective _ (g.theorem_2_4 k.orbit.good _ (q.smaller_full a g t m))

theorem smaller_val (v : Smaller k) :
    (q.smaller a g t m v).val = (g.lift k.orbit.good (reduced k.xs k.s k.z) v).val := rfl

theorem smaller_cycle (v : Smaller k) :
    (b.charts r).ac (good k.xs k.s) k.s (reduced k.xs k.s k.z) (q.smaller a g t m v).val =
      GoodPacket.prediction k.orbit.good (reduced k.xs k.s k.z) v :=
  ((g.theorem_3_16 k.orbit.good _ (q.smaller_full a g t m)).output v).cycle

end Sections

end BMSZ.Theory.MixedParameter
