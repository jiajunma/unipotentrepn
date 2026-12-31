import CombUnipotent.Theory.OrthogonalFree

/-! # Proposition 12.1 on the literal special unipotent packet -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open FinalTwist

namespace Orthogonal

variable {S : Stage} {T : Tower} {C : Charts T} {s : Kind} {z : Signs}
    {u : Position C S s z} {a b c : T.A}

open Central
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
  [hVogan : Fact (LocalData.VoganOn D)] [hLinearModels : Fact (LocalData.LinearModelsOn D)] {Y : Type}
    {h : DualOrbit S.rows (root .D)} {v : Position C S .D z}
    {ρ : Y → Action (SpecialGroup S)} {P : Central.Parameters D S}

theorem double (g : ConstructionModel D C) (m : ParabolicInput D C h z)
    (p : Connected D Y S.rows .D z .I)
    (hn : ¬∀ x ∈ S.rows, x % 2 = 0) :
    Nat.card (C.Unip S.rows .D z) = 2 * Nat.card Y := by
  obtain ⟨⟨e⟩,_⟩ := m.classification g
  rw [← Nat.card_congr e,← Construction.count_spec h,Construction.count_D,ite_eq_right hn,p.count]

theorem converse (he : S.ideal = P.ideal)
    (g : ConstructionModel D C) (m : ParabolicInput D C h z)
    (hs : Distinct v) (p : Connected D Y S.rows .D z .I) (hh : Hits v ρ)
    (ha : v.Killed P.ideal a) (hf : DetFixed v a) : ∀ x ∈ S.rows, x % 2 = 0 := by
  by_contra hn
  have := p.finite
  have hsum : S.rows.sum % 2 = 0 := h.size
  have hw : P.χ P.F.w = 0 := by
    by_contra hne
    exact hn (very_even_good_empty.mpr ((P.split (fun _ ↦ hsum)).mp hne).2.2)
  obtain ⟨hi,hg,q,hk⟩ := ha
  have hb := (q.belongs_iff).mpr ⟨hi,hg,(q.single hi (Central.Parameters.singular he hw)).mp
    (by rw [he]; exact hk)⟩
  exact free hs hh (double g m p hn) ⟨a,hb⟩ hf

/-- Proposition 12.1 for an actual class satisfying (2.2).
Only in the presence of an odd row do we ask for a constituent
of the restriction to the specified connected packet. -/
theorem proposition_12_1 (A : P.Action) (he : S.ideal = P.ideal)
    (g : ConstructionModel D C) (m : ParabolicInput D C h z)
    (hs : Distinct v)
    (hr : (¬∀ x ∈ S.rows, x % 2 = 0) → ∃ (Y : Type) (ρ : Y → Action (SpecialGroup S)),
      Connected D Y S.rows .D z .I ∧ Hits v ρ)
    (ha : v.Killed P.ideal a) :
    DetFixed v a ↔ ∀ x ∈ S.rows, x % 2 = 0 := by
  refine ⟨fun hf ↦ ?_,fun h ↦ Central.Parameters.bad_fixed A v.kind h ha⟩
  by_contra hn
  obtain ⟨Y,ρ,p,hh⟩ := hr hn
  exact hn (converse he g m hs p hh ha hf)

end Orthogonal

end BMSZ.Theory
