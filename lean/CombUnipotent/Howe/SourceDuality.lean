import CombUnipotent.Howe.SmoothPartner
import CombUnipotent.Howe.Isotypic
import CombUnipotent.Howe.SourceOccurrence

/-!
# Smooth Howe duality starting from the source alone

Choose the smooth dual using the existence theorem on the given cover.
Its bidual identification uses the transpose of the identity. In the
isotypic convention the source itself occurs on the right of the tensor,
and its smooth dual enters the diagonal coinvariants.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodCoinvariant Theory.InducedUnitary Symplectic QuotientDual
open BMSZ.Howe.SmoothTower

namespace CasselmanWallach
variable {A : ClassicalGroup} {d : A.CoverData} {X : Action A.G}
  (a : CasselmanWallach d (operators X))

def smoothDual : Action A.G := a.smooth_partner.choose

def dualEvaluation : Pairing X.V a.smoothDual.V := a.smooth_partner.choose_spec.choose

theorem dual_pairing :
    Contragredient d (operators X) (operators a.smoothDual) a.dualEvaluation :=
  a.smooth_partner.choose_spec.choose_spec

theorem smooth_bidual : Isomorphic a.dual_pairing.right.smoothDual X :=
  ⟨a.dual_pairing.right.dual_pairing.dualEquiv a.dual_pairing.swapped,
    a.dual_pairing.right.dual_pairing.dualEquiv_intertwines a.dual_pairing.swapped⟩

end CasselmanWallach

namespace SchrödingerPair
variable {S A : ClassicalGroup} {P : SchrödingerPair S A}
  {X : Action A.G} {Y : Action S.G}

def sourceLift (P : SchrödingerPair S A) (a : CasselmanWallach P.source (operators X)) :
    Action S.G :=
  letI := a.dual_pairing.right.poly
  P.fullObject (operators a.smoothDual)

variable (a : CasselmanWallach P.source (operators X))

theorem sourceLift_cw : CasselmanWallach P.target (operators (P.sourceLift a)) := by
  have := a.dual_pairing.right.poly
  exact P.fullProjection_cw a.smoothDual a.dual_pairing.right

theorem sourceLift_isotypic (sx : X.Simple) :
    Isomorphic (P.sourceQuotient X) (tensor (P.sourceLift a) X) := by
  have := a.dual_pairing.right.poly
  exact P.source_isomorphic a.dual_pairing sx (a.dual_pairing.simple_iff.mp sx)

theorem sourceLift_nonzero : P.SourceOccurs X ↔ Nontrivial (P.sourceLift a).V := by
  have := a.dual_pairing.right.poly
  exact P.source_occurrence a.dual_pairing

theorem sourceLift_quotient (sx : X.Simple)
    (hy : CasselmanWallach P.target (operators Y)) (sy : Y.Simple) :
    P.howePair.Paired X Y ↔ (P.sourceLift a).Quotient Y := by
  have := a.dual_pairing.right.poly
  exact P.paired_iff_quotient a.dual_pairing sx (a.dual_pairing.simple_iff.mp sx) hy sy

include a in
theorem source_occurs_iff_paired (sx : X.Simple) :
    P.SourceOccurs X ↔ ∃ Y : Action S.G, P.howePair.Paired X Y := by
  rw [P.sourceLift_nonzero a]
  constructor
  · intro h
    obtain ⟨Y,hy,sy,q⟩ := simple_factor (X := P.sourceLift a) (P.sourceLift_cw a)
    exact ⟨Y,(P.sourceLift_quotient a sx hy sy).mpr q⟩
  rintro ⟨Y,h⟩
  have hy : CasselmanWallach P.target (operators Y) := h.2.2.1
  have sy : Y.Simple := h.2.2.2.1
  exact quotient_nonzero ((P.sourceLift_quotient a sx hy sy).mp h) sy

include a in
theorem source_duality (sx : X.Simple) (h : P.SourceOccurs X) :
    ∃ Y : Action S.G, P.howePair.Paired X Y ∧ P.howePair.W.AtMostOne (tensor Y X) ∧
      ∀ Z : Action S.G, P.howePair.Paired X Z → Isomorphic Y Z := by
  obtain ⟨Y,k⟩ := (P.source_occurs_iff_paired a sx).mp h
  exact ⟨Y,k,P.paired_multiplicity a sx k.2.2.1 k.2.2.2.1,fun _ ↦ P.paired_target k⟩

end SchrödingerPair
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
