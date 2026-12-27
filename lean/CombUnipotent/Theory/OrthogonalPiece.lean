import CombUnipotent.Theory.OrthogonalSaturation

/-! # A direct summand on the actual determinant kernel -/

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

/-- Special orthogonal subgroup, or its inverse image on a cover. -/
abbrev SpecialGroup (S : Stage) := (determinant S).val.ker

/-- One nonzero direct summand of the actual restriction. No exhaustion
of the restriction or multiplicity formula is part of this condition. -/
structure Piece (u : Position C S s z) (a : T.A) (Y : Action (SpecialGroup S)) where
  nonzero : Nontrivial Y.V
  embed : Y.V →L[ℂ] (T.rep s z a).V
  project : (T.rep s z a).V →L[ℂ] Y.V
  left : ∀ x, project (embed x) = x
  embedding : ∀ g : SpecialGroup S, ∀ x, embed (Y.act g x) = u.action a g.val (embed x)
  projection : ∀ g : SpecialGroup S, ∀ x, project (u.action a g.val x) = Y.act g (project x)

theorem Piece.related {Y : Action (SpecialGroup S)} (A : Piece u a Y) (B : Piece u b Y) :
    Related u a b := by
  refine ⟨B.embed.comp A.project,?_,?_⟩
  · intro g hg x
    let k : SpecialGroup S := ⟨g,hg⟩
    change B.embed (A.project (u.action a k.val x)) = _
    rw [A.projection,B.embedding]
    rfl
  · have := A.nonzero
    obtain ⟨x,hx⟩ := exists_ne (0 : Y.V)
    intro he
    have h := DFunLike.congr_fun he (A.embed x)
    change B.embed (A.project (A.embed x)) = 0 at h
    rw [A.left] at h
    exact hx ((B.left x).symm.trans ((congrArg B.project h).trans (map_zero _)))

/-- Different labels in the packet represent distinct simple objects.
The formulation uses only the vanishing of morphisms between them. -/
def Distinct (u : Position C S s z) :=
  ∀ x y : C.Unip S.rows s z, x ≠ y → Separated u x.val y.val

/-- Each packet member contributes a constituent to this list of
representatives of the connected packet. -/
def Hits (u : Position C S s z) {Y : Type} (ρ : Y → Action (SpecialGroup S)) :=
  ∀ x : C.Unip S.rows s z, ∃ y, Nonempty (Piece u x.val (ρ y))

end Orthogonal

end BMSZ.Theory
