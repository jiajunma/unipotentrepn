import CombUnipotent.Theory.CentralTransport

/-! # Theorem 2.1 on the six rows using the maximal stable ideal in (2.2) -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.SectionTen TypeAPacket

namespace Central.Parameters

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
  [hVogan : Fact (LocalData.VoganOn D)] [hLinearModels : Fact (LocalData.LinearModelsOn D)] {S : Stage} {s : Kind} {z : Signs}
    {T : Tower} {C : Charts T} {u : Position C S s z} {h : DualOrbit S.rows (root s)}
    {P : Parameters D S} {H : Type} [Group H] {B : P.F.Action H}
    {K : TwoSidedIdeal S.R}

namespace Chart
open UnitaryLift

variable (c : Chart P B u) (A : P.Action) (r : u.Differentiated)
    (g : ConstructionModel D C) (m : ParabolicInput D C h z)
    (hk : Maximal (B.Admissible P.χ) K)
include c A r g m hk

theorem classification :
    Nonempty (Induced h z ≃ (u.packet K).U) ∧
      Construction.count? S.rows s z = some (Nat.card (u.packet K).U) ∧
        ∀ x : (u.packet K).U, Unitarizable ((u.packet K).rep x) :=
  (c.full A h m.quaternionic hk).classification r g m

theorem action_form {cw : Set (BMSZ.Theory.Action (T.G s z))}
    (atlas : ∀ X ∈ cw, X.Simple → ∃ a ∈ T.cw s z,
      Nonempty (BMSZ.Theory.Action.Match X (T.rep s z a)))
    {X : BMSZ.Theory.Action (T.G s z)} (hx : X ∈ cw) (hs : X.Simple)
    (hg : Genuine S.native.defining (u.pull X))
    {d : S.R →ₐ[ℂ] Module.End ℂ X.V} (hd : Compatible S.dirs (u.pull X) d)
    (hK : ∀ t ∈ K, ∀ x, d t x = 0) : Unitarizable X := by
  obtain ⟨a,ha,⟨f⟩⟩ := atlas X hx hs
  have hb : u.Killed K a := Position.transfer r f ha hs hg hd hK
  exact matched_unitary f hs ((c.classification A r g m hk).2.2 ⟨a,hb⟩)

end Chart
end Central.Parameters

end BMSZ.Theory
