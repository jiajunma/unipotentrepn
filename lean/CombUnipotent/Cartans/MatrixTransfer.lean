import CombUnipotent.Cartans.MatrixList

/-! # Double cosets for the Cartan list on the actual integral factor -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal
open Continuation

variable {G H Z : Type} [Group G] [Group H]

def DoubleCosets.changeGroups {U : Z → Row G} {R : Row G}
    (D : DoubleCosets id U R) (f : H →* G) (S : Row H) (E : R.line.Reindex S.line)
    (h : ∀ x, E.ambient (R.incl (f x)) = S.incl x) :
    DoubleCosets id (fun z ↦ (U z).pull f) S where
  chart z := (D.chart z).reindex E
  square z x := (congrArg E.ambient (D.square z (f x))).trans (h x)
  apart := (D.reindex E).apart
  cover := (D.reindex E).cover

namespace EvenReal

open Wreath.TypeD Wreath.TypeD.Lines
attribute [local instance] even_normal

variable (t s r c d : ℕ)

variable {t s r c d} {A : Component} (e : A.b.full = false)
  (h : A.S.rank = (listSource t s r c d).rank)

def toMatrix (e : A.b.full = false)
    (h : A.S.rank = (listSource t s r c d).rank) :
    factorGroup A ≃* even (TypeD.Coordinates t s r c d) :=
  ((parityEquiv e).trans (evenCongr (Fintype.equivOfCardEq h))).trans
    (evenCongr (letters t s r c d).symm)

abbrev listed (h : A.S.rank = (listSource t s r c d).rank) : Row (factorGroup A) :=
  ⟨SignedPerm (listSource t s r c d).K,
    (rename (Fintype.equivOfCardEq h)).comp (factorGroup A).subtype,
    lineOf (listSource t s r c d) (inducing_inj _ _ (sizesD t s r c d))⟩

theorem commutes (g : factorGroup A) :
    (toList t s r c d).ambient ((full t s r c d).incl (toMatrix e h g)) =
      (listed h).incl g := by
  exact rename_symm (letters t s r c d).symm (rename (Fintype.equivOfCardEq h) g.val)

def transfer {o : Z → SignedPerm (TypeD.Coordinates t s r c d)}
    (D : DoubleCosets id (fun z ↦ real t s r c d (o z)) (full t s r c d))
    (e : A.b.full = false) (h : A.S.rank = (listSource t s r c d).rank) :
    DoubleCosets id (fun z ↦ (real t s r c d (o z)).pull (toMatrix e h).toMonoidHom)
      (listed h) :=
  D.changeGroups (toMatrix e h).toMonoidHom (listed h) (toList t s r c d) (commutes e h)

theorem row_eq (h : A.S.rank = (listSource t s r c d).rank) :
    rowOf A (listSource t s r c d) (inducing_inj _ _ (sizesD t s r c d)) = some (listed h) :=
  dite_eq_left h

end EvenReal

end BMSZ.Counting.Cartans
