import CombUnipotent.Symmetric.MarkedLengthConclusion
import CombUnipotent.Symmetric.MarkedLineDiagonal
import CombUnipotent.Symmetric.MarkedTopAdmissible
import CombUnipotent.Symmetric.MarkedHaarInclusion

/-! # Inclusion on simple classes and one-parameter systems -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open Module BMSZ.Theory BMSZ.Theory.InducedUnitary BMSZ.Analysis BMSZ.Analysis.QuotientDual
open BMSZ.Analysis.SectionTen BMSZ.Counting.Symmetric.Marked BMSZ.Counting.Symmetric.Marked.FiniteIrrep

theorem line_has_length {G : Type} [Group G] [TopologicalSpace G] {K : Type} [Group K]
    [TopologicalSpace K] (i : K →* G) {V I : Type} [AddCommGroup V] [Module ℂ V]
    (P : Moment.Paths V G I) (hp : OneParameterPaths P) (χ : G →* ℂ) (hc : Continuous χ) :
    StrongFrechet (lineAction χ) ∧ ∃ D : Moment.Differential P (operators (lineAction χ)), HarishChandra.FiniteLength (π := operators (lineAction χ)) i D := by
  exact ⟨(line_mem_admissible i χ hc).1, ⟨lineDifferential P χ hp hc, line_length i P χ hp hc⟩⟩

theorem comparison_is_inclusion {G : Type} [Group G] [TopologicalSpace G] [IsMulCommutative G]
    {A B : Set (Action G)} (hA : ClassConditions A) (hB : ClassConditions B) (i : A ⊆ B)
    (p : simpleClasses A) :
    compareClasses hA hB p = includeClasses i p := by
  apply (continuousClassEquiv hB).injective
  rw [continuousClassEquiv_include hA hB i p]
  exact (continuousClassEquiv hB).apply_symm_apply (continuousClassEquiv hA p)

theorem included_character {G : Type} [Group G] [TopologicalSpace G] [IsMulCommutative G]
    {A B : Set (Action G)} (hA : ClassConditions A) (hB : ClassConditions B) (i : A ⊆ B)
    (X : SimpleObject A) :
    FiniteIrrep.characterEquiv G (continuousClassEquiv hB (topClass (includeObject i X))).val = FiniteIrrep.characterEquiv G (continuousClassEquiv hA (topClass X)).val := by
  rw [← includeClasses_apply i X, continuousClassEquiv_include hA hB i (topClass X)]

theorem subclass_conditions {G : Type} [Group G] [TopologicalSpace G] {A B : Set (Action G)}
    (i : A ⊆ B) (hB : ClassConditions B) (hs : ∀ χ : G →* ℂ, Continuous χ → lineAction χ ∈ A) :
    ClassConditions A := by
  refine { finite := ?_, strong := ?_, lines := ?_ }
  · intro X
    exact hB.finite (includeObject i X)
  · intro X v
    exact hB.strong (includeObject i X) v
  · intro χ hχ
    exact hs χ hχ

theorem inverse_character_line {G : Type} [Group G] [TopologicalSpace G] [IsMulCommutative G]
    {A : Set (Action G)} (hA : ClassConditions A) (χ : G →* ℂ) (hc : Continuous χ)
    (p : ContinuousClasses G) (hp : FiniteIrrep.characterEquiv G p.val = χ) :
    (continuousClassEquiv hA).symm p = topClass (A := A) ⟨lineAction χ, hA.lines χ hc, lineAction_simple χ⟩ := by
  rw [continuousClassEquiv_symm hA p]
  apply congrArg (topClass (A := A))
  apply Subtype.ext
  change lineAction (FiniteIrrep.characterEquiv G p.val) = lineAction χ
  rw [hp]

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep
