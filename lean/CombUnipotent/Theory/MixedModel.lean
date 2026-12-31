import CombUnipotent.Theory.ReductionLevi

/-! # Induction on actual actions, the packet bijection and unitarity in arbitrary parity -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open PacketWeight
variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)] [hClifford : Fact (LocalData.CliffordOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]
  [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hVogan : Fact (LocalData.VoganOn D)] [hLinearModels : Fact (LocalData.LinearModelsOn D)] {xs : DualPart} {s : Kind}
  {h : DualOrbit xs (root s)} {z : Signs} {T : Tower} {C : Charts T} {L : A.Linear}

abbrev Charts.Residual (C : Charts T) (xs : DualPart) (s : Kind) (z : Signs) :=
  C.Unip (good xs s) s (reduced xs s z)

/-- An ambient action for every induction. The composition factors
satisfy the packet cut, with multiplicities subject to the linear
character identities. No induction function into the target packet
is required. -/
structure MixedModel (D : LocalData) [Fact (LocalData.CliffordOn D)] (C : Charts T)
    (h : DualOrbit xs (root s)) (z : Signs) (L : A.Linear) where
  bad : BadModel D h L
  linear : GLUnitary.Family L
  registered : linear ∈ D.linearFamilies L
  induction : L.model.U × C.Residual xs s z → Action (T.G s z)
  normalized : ∀ a, FromLevi s linear a.1
    (T.rep s (reduced xs s z) a.2.val) (induction a)
  mult : L.model.U × C.Residual xs s z → C.Unip xs s z →₀ ℕ
  series : ∀ a, T.Factors s z (induction a) (Finsupp.mapDomain Subtype.val (mult a))
  comparison : ReductionIdentity bad z mult

namespace MixedModel
variable (b : MixedModel D C h z L) (g : ConstructionModel D C) (hf : Fits xs s z)

omit hCharacterAction hPrimitive hRegularCharacters hFamilyOrder hGeometricCut hATranslation
  hAFiltration hAFamilies hACartans hVogan hLinearModels in
include b in
theorem residual : Full D (C.Residual xs s z) (good xs s) s (reduced xs s z) :=
  b.comparison.residual

/-- The conclusion of (2.3) keeps the topological intertwiner
to the original inducing space, together with the normalized
model on the fixed representative. -/
structure Conclusion (f : L.model.U × C.Residual xs s z → C.Unip xs s z) : Prop where
  bijective : Function.Bijective f
  count : Construction.count? xs s z = some (Nat.card (C.Unip xs s z))
  identifies : ∀ a, Nonempty (Action.Match (T.rep s z (f a).val) (b.induction a))
  normalized : ∀ a, FromLevi s b.linear a.1
    (T.rep s (reduced xs s z) a.2.val) (T.rep s z (f a).val)
  unitary : C.Unitarity xs s z

include g hf in
theorem theorem_2_3 : ∃ f, b.Conclusion f := by
  obtain ⟨f,hw,hb,hc⟩ := b.comparison.induction hf (g.realized h.good (reduced xs s z))
  have hi (a) : Nonempty (Action.Match (T.rep s z (f a).val) (b.induction a)) := by
    apply (b.series a).simple_subobject
    rw [hw]
    simp [atom]
  have hn (a) : FromLevi s b.linear a.1 (T.rep s (reduced xs s z) a.2.val)
      (T.rep s z (f a).val) := (b.normalized a).pull (hi a).some
  refine ⟨f,hb,hc,hi,hn,?_⟩
  intro x
  obtain ⟨a,rfl⟩ := hb.surjective x
  exact (hn a).unitary b.bad b.registered
    (g.theorem_2_1_good h.good (reduced xs s z) b.residual a.2) (f a).property.irr.2

def classes (b : MixedModel D C h z L) (g : ConstructionModel D C) (hf : Fits xs s z) : Induced h z ≃ C.Unip xs s z := by
  let ind := b.theorem_2_3 g hf
  let smaller := Equiv.ofBijective _ (g.theorem_2_4 h.good (reduced xs s z) b.residual)
  unfold Induced
  rw [ite_eq_left hf]
  exact (b.bad.gl.symm.prodCongr smaller).trans (Equiv.ofBijective ind.choose ind.choose_spec.bijective)

end MixedModel

end BMSZ.Theory
