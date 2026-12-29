import CombUnipotent.Howe.ConjugateSimple
import CombUnipotent.Howe.ReversedPair

/-!
# Occurrence under the target action alone

Both sides use the original Schwartz representation. Conjugating a
map and its argument identifies the one-sided test with the source
test for the normalized pair in the other order.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Heisenberg Heisenberg.TensorIdentification Theory Theory.InducedUnitary
open SectionTen.Moment.Cycle.Stabilizer.FamilyBounds Bar Contragredient

variable {S A : ClassicalGroup} (P : SchrödingerPair S A) (Y : Action S.G)

def targetMaps : Submodule ℂ (Model P.dim →L[ℂ] Y.V) where
  carrier := {T | ∀ g w, T (P.targetOperators g w) = operators Y g (T w)}
  zero_mem' := by
    intro g w
    exact (map_zero (operators Y g)).symm
  add_mem' := by
    intro T R ht hr g w
    change T (P.targetOperators g w) + R (P.targetOperators g w) = operators Y g (T w + R w)
    rw [ht,hr,map_add]
  smul_mem' := by
    intro c T ht g w
    change c • T (P.targetOperators g w) = operators Y g (c • T w)
    rw [ht,map_smul]

def TargetOccurs : Prop := ∃ (T : P.targetMaps Y) (w : Model P.dim), T.val w ≠ 0

variable {P Y} (c : CasselmanWallach P.target (operators Y))

def exchangeMaps :
    P.targetMaps Y ≃ₗ⋆[ℂ] P.reversed.sourceMaps (conjugateRep c) where
  toFun T := ⟨(toBar (E := Y.V)).comp (T.val.comp conjugation),by
    intro g w
    change toBar (T.val (bar (bar (P.targetOperators g (bar w))))) =
      toBar (operators Y g (T.val (bar w)))
    rw [bar_bar,T.prop g]⟩
  invFun T := ⟨(ofBar (E := Y.V)).comp (T.val.comp conjugation),by
    intro g w
    have e := T.prop g (bar w)
    change T.val (bar (P.targetOperators g (bar (bar w)))) =
      toBar (operators Y g (ofBar (T.val (bar w)))) at e
    rw [bar_bar] at e
    exact congrArg (ofBar (E := Y.V)) e⟩
  left_inv T := by
    apply Subtype.ext
    ext w
    change T.val (bar (bar w)) = T.val w
    rw [bar_bar]
  right_inv T := by
    apply Subtype.ext
    ext w
    change T.val (bar (bar w)) = T.val w
    rw [bar_bar]
  map_add' _ _ := rfl
  map_smul' z T := by
    apply Subtype.ext
    ext w
    exact map_smulₛₗ (toBar (E := Y.V)) z (T.val (bar w))

theorem exchange_occurrence : P.TargetOccurs Y ↔ P.reversed.SourceOccurs (conjugateRep c) := by
  constructor
  · rintro ⟨T,w,hw⟩
    refine ⟨exchangeMaps c T,bar w,?_⟩
    change T.val (bar (bar w)) ≠ 0
    rwa [bar_bar]
  rintro ⟨T,w,hw⟩
  refine ⟨(exchangeMaps c).symm T,bar w,?_⟩
  change T.val (bar (bar w)) ≠ 0
  rwa [bar_bar]

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
