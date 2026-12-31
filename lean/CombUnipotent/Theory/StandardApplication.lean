import CombUnipotent.Theory.StandardClasses

/-! # The mixed parameterization of (2.2) by the literal section models -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

namespace Langlands.StandardSections.Models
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
  [hNormalizedTrace : Fact (LocalData.NormalizedTraceOn D)] {S : Stage} {s : Kind}
    {z : Signs} {T : Tower} {C : Charts T} {u : Position C S s z}
    {L : A.Linear} {h : DualOrbit S.rows (root s)} {Q : ParabolicFamily D C h z L}
    {K : Set S.R} {cw : Set (Action (T.G s z))}
    (m : Models Q.ambient) (g : ConstructionModel D C) (ht : Q.Registered)
    (a : Paper.Atlas T s z cw) (r : u.Differentiated) (k : FullIdeal D u K)
include m g ht

/-- The actual representatives used for normalized induction are the
target labels in the fixed atlas. -/
theorem enumeration (a : Paper.Atlas T s z cw) :
    ∃ e : L.model.U × C.Residual S.rows s z ≃ C.Unip S.rows s z,
      (∀ x, (e x).val = Q.ind x) ∧
      Construction.count? S.rows s z = some (Nat.card (C.Unip S.rows s z)) ∧
      ∀ x, FromLevi s Q.linear x.1 (T.rep s (reduced S.rows s z) x.2.val)
        (T.rep s z (Q.ind x)) ∧ UnitaryLift.Unitarizable (T.rep s z (Q.ind x)) := by
  obtain ⟨f,hf,_⟩ := m.theorem_2_3 g ht
  have he (x) : (f x).val = Q.ind x :=
    a.same (f x).property.irr (Q.cw x) (hf.identifies x)
  refine ⟨Equiv.ofBijective f hf.bijective,he,hf.count,fun x ↦ ?_⟩
  rw [← he x]
  exact ⟨hf.normalized x,hf.unitary _⟩

include a r k in
theorem representatives : Paper.Representatives (Paper.Special u cw K)
    (fun x ↦ T.rep s z (Q.ind x)) := by
  obtain ⟨e,he,_⟩ := m.enumeration g ht a
  exact a.induced r k Q.ind Q.cw e fun x ↦ by rw [he]; exact ⟨.refl _⟩

include a r k in
theorem classification :
    (∃ j : L.model.U × C.Residual S.rows s z ≃ Paper.Classes (Paper.Special u cw K),
      ∀ x, ∃ hx : Paper.Special u cw K (T.rep s z (Q.ind x)),
        j x = Quotient.mk (Paper.iso _) ⟨T.rep s z (Q.ind x),hx⟩) ∧
    Finite (Paper.Classes (Paper.Special u cw K)) ∧
    Nat.card (Paper.Classes (Paper.Special u cw K)) = Construction.count S.rows s z ∧
    ∀ X, Paper.Special u cw K X → UnitaryLift.Unitarizable X := by
  let i := m.representatives g ht a r k
  refine ⟨⟨i.equivalence,fun x ↦ ⟨i.member x,rfl⟩⟩,?_⟩
  obtain ⟨e,_,_,hu⟩ := m.enumeration g ht a
  let f := ((m.comparison ht).model g (Q.tested ht)).classes g Q.fits
  let w := f.trans e.symm
  exact i.conclusions (Finite.of_equiv _ w)
    ((Nat.card_congr w).symm.trans (Construction.count_spec h z).symm)
    (fun x ↦ (hu x).2)

end Langlands.StandardSections.Models

end BMSZ.Theory
