import CombUnipotent.Symmetric.MarkedLengthClassInclusion

/-! # The same continuous character on both simple quotients -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open Module BMSZ.Theory BMSZ.Theory.InducedUnitary
open BMSZ.Analysis BMSZ.Analysis.QuotientDual BMSZ.Analysis.SectionTen
open MeasureTheory

variable {G K : Type} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
  (i : K →* G) {V I : Type} [AddCommGroup V] [Module ℂ V]
  (P : Moment.Paths V G I)

abbrev ContinuousCharacters (G : Type) [Group G] [TopologicalSpace G] :=
  {χ : G →* ℂ // Continuous χ}

section Characters

variable [IsMulCommutative G] {A B : Set (Action G)} (hA : ClassConditions A)

def charClassEquiv (G : Type) [Group G] [TopologicalSpace G] [IsMulCommutative G] :
    ContinuousClasses G ≃ ContinuousCharacters G :=
  Equiv.subtypeEquiv (characterEquiv G) (fun _ ↦ Iff.rfl)

def simpleCharacterEquiv (hA : ClassConditions A) :
    simpleClasses A ≃ ContinuousCharacters G :=
  (continuousClassEquiv hA).trans (charClassEquiv G)

include hA in
theorem simpleCharacterEquiv_action (X : SimpleObject A) (g : G) (v : X.val.V) :
    X.val.act g v = (simpleCharacterEquiv hA (topClass X)).val g • v :=
  continuousClassEquiv_action hA X g v

include hA in
theorem simpleCharacterEquiv_include (hB : ClassConditions B) (j : A ⊆ B)
    (X : SimpleObject A) :
    simpleCharacterEquiv hB (includeClasses j (topClass X)) =
      simpleCharacterEquiv hA (topClass X) :=
  Subtype.ext (included_character hA hB j X)

include hA in
theorem simpleCharacterEquiv_symm (χ : ContinuousCharacters G) :
    (simpleCharacterEquiv hA).symm χ =
      topClass (A := A) ⟨lineAction χ.val, hA.lines χ.val χ.property,
        lineAction_simple χ.val⟩ :=
  inverse_character_line hA χ.val χ.property ((charClassEquiv G).symm χ)
    (congrArg Subtype.val ((charClassEquiv G).apply_symm_apply χ))

end Characters

variable [Finite I]

/-- A quotient comparison that does not require any choice of Haar measure
or any commutativity instance in its statement. -/
def LengthComparison : Prop :=
  let A := lengthActions i P
  let B := admissibleActions i
  let j := length_subset_admissible i P
  Function.Bijective (includeClasses j) ∧
  ∃ (hA : ClassConditions A) (hB : ClassConditions B)
    (F : simpleClasses A ≃ ContinuousCharacters G)
    (E : simpleClasses B ≃ ContinuousCharacters G),
    (∀ X : SimpleObject A, E (includeClasses j (topClass X)) = F (topClass X)) ∧
    (∀ (X : SimpleObject A) (g : G) (v : X.val.V),
      X.val.act g v = (F (topClass X)).val g • v) ∧
    (∀ (X : SimpleObject B) (g : G) (v : X.val.V),
      X.val.act g v = (E (topClass X)).val g • v) ∧
    (∀ χ, F.symm χ = topClass (A := A)
      ⟨lineAction χ.val, hA.lines χ.val χ.property, lineAction_simple χ.val⟩) ∧
    ∀ χ, E.symm χ = topClass (A := B)
      ⟨lineAction χ.val, hB.lines χ.val χ.property, lineAction_simple χ.val⟩

theorem lengthComparison [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] (dk : Measure K)
    [IsFiniteMeasure dk] [dk.IsOpenPosMeasure] [dk.IsMulRightInvariant]
    [SecondCountableTopology K] [IsMulCommutative G] [ContinuousInv G]
    (hi : Continuous i) (hp : OneParameterPaths P) :
    LengthComparison i P := by
  have hA := lengthClassConditions i P dk hi hp
  have hB := admissibleClassConditions i dk hi
  have j := length_subset_admissible i P
  exact ⟨includeClasses_bijective hA hB j, hA, hB, simpleCharacterEquiv hA,
    simpleCharacterEquiv hB, simpleCharacterEquiv_include hA hB j,
    simpleCharacterEquiv_action hA, simpleCharacterEquiv_action hB,
    simpleCharacterEquiv_symm hA, simpleCharacterEquiv_symm hB⟩

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep
