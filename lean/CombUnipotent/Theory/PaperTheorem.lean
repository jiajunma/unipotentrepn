import CombUnipotent.Theory.PaperRow

/-! # Theorem 2.1 and the count for the quotient of smooth actions satisfying (2.2) -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.SectionTen TypeAPacket GoodUnitary.Fair
open UnitaryLift TypeA

namespace Paper

variable {G : Type} [Group G] {P : Action G → Prop} {n : ℕ}

theorem Representatives.conclusions {U : Type} {π : U → Action G}
    (r : Representatives P π) (h : Finite U) (hc : Nat.card U = n)
    (hu : ∀ x, Unitarizable (π x)) :
    Finite (Classes P) ∧ Nat.card (Classes P) = n ∧ ∀ X, P X → Unitarizable X := by
  obtain ⟨e,f⟩ := r.count_and_form (congrArg some hc.symm) hu
  exact ⟨Finite.of_equiv U r.equivalence,(Option.some.inj e).symm,f⟩

variable {D : LocalData}
  [hNormalizedCenter : Fact (LocalData.NormalizedCenterOn D)]
  [hInducedSupport : Fact (LocalData.InducedSupportOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]
  [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hVogan : Fact (LocalData.VoganOn D)] [hLinearModels : Fact (LocalData.LinearModelsOn D)]

theorem Row.count_and_form (w : Row D P n) :
    Finite (Classes P) ∧ Nat.card (Classes P) = n ∧ ∀ X, P X → Unitarizable X := by
  cases w with
  | @linear L F B f d c =>
    obtain ⟨eq,hu⟩ := B.count_and_form f d c
    exact (typeA B.atlas B.regular (plain _) L.rows).conclusions
      (@Finite.of_fintype _ B.problem.model.irreds) eq hu
  | @unitary C cv pq xs hs Q E F k v c a d =>
    obtain ⟨eq,hu⟩ := k.count_and_form v c
    have : Finite (C.data.Packet (cv,pq) xs) := @Finite.of_fintype _ E.problem.model.irreds
    exact (typeA a d (C.deck (cv,pq)) xs).conclusions
      (Finite.of_equiv _ (C.classes _ _).symm) eq hu
  | @other _ _ _ T S C s z u h Q H _ B K cw chart A r g m hk a =>
    obtain ⟨⟨e⟩,_,hu⟩ := chart.classification A r g m hk
    exact (Paper.other a r K).conclusions (Finite.of_equiv _ e)
      ((Nat.card_congr e).symm.trans (Construction.count_spec h z).symm) hu

/-- JAMS Theorem 2.1 for an arbitrary action, allowing all ten rows. -/
theorem theorem_2_1 (w : Row D P n) {X : Action G} (h : P X) :
    ∃ Q : Hermitian X.V, Continuous (fun u : X.V × X.V ↦ Q.B u.1 u.2) ∧
      Q.Definite 1 ⊤ ∧ ∀ (g : G) x y, Q.B (X.act g x) (X.act g y) = Q.B x y :=
  w.count_and_form.2.2 X h

end Paper

end BMSZ.Theory
