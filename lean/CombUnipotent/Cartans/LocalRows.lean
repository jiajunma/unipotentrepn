import CombUnipotent.Cartans.Faithful

/-! # Concrete coset spaces for the ordinary and quaternionic inductions -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal
open Continuation

variable {G H : Type} [Group G] [Group H]

def rowTrace : Option (Row G) → G → ℂ
  | none => 0
  | some R => R.trace

def pairRows (R : Option (Row G)) (S : Option (Row H)) : Option (Row (G × H)) :=
  R.bind (fun r ↦ S.map (r.prod ·))

theorem pairRows_trace (R : Option (Row G)) (S : Option (Row H)) :
    rowTrace (pairRows R S) = external (rowTrace R) (rowTrace S) := by
  cases R with
  | none => funext g; exact (zero_mul _).symm
  | some r =>
    cases S with
    | none => funext g; exact (mul_zero _).symm
    | some s => exact r.trace_prod s

def rowOf (c : Component) (S : Source) (hi : Function.Injective S.incl) :
    Option (Row (factorGroup c)) :=
  if h : c.S.rank = S.rank then
    some ⟨SignedPerm S.K, (rename (Fintype.equivOfCardEq h)).comp (factorGroup c).subtype,
      lineOf S hi⟩
  else none

theorem rowOf_trace (c : Component) (S : Source) (hi : Function.Injective S.incl) :
    rowTrace (rowOf c S hi) = sourceTrace c S := by
  unfold rowOf sourceTrace
  split <;> rfl

variable {c d : Component} {P : YoungDiagram}
  (hp : Ranked c (P,P)) (hf : c.b.full = false) (u : Bool)

def symplecticRow (hg : d.b.full = true) (S : Source) (hi : Function.Injective S.incl) :
    Option (Row (factorGroup c × factorGroup d)) :=
  if h : d.S.rank = S.rank then
    let φ := (even (Letters P.card)).subtype.prodMap (MonoidHom.id (SignedPerm S.K))
    let hφ : Function.Injective φ := prod_inj (even _).subtype_injective Function.injective_id
    let e := (halfEquiv hp hf u).prodCongr
      (fullEquiv (S := S) hg (Fintype.equivOfCardEq h))
    some ⟨_,φ.comp e.toMonoidHom,((starLine P.card).prod (lineOf S hi)).along φ hφ⟩
  else none

theorem symplecticRow_trace (hg : d.b.full = true) (S : Source) (hi : Function.Injective S.incl) :
    rowTrace (symplecticRow hp hf u hg S hi) = symplecticTrace hp hf u hg S := by
  unfold symplecticRow symplecticTrace
  split
  · next h =>
    funext g
    let φ := (even (Letters P.card)).subtype.prodMap (MonoidHom.id (SignedPerm S.K))
    let e := (halfEquiv hp hf u).prodCongr
      (fullEquiv (S := S) hg (Fintype.equivOfCardEq h))
    exact congrFun ((starLine P.card).through_product (lineOf S hi) φ
      (prod_inj (even _).subtype_injective Function.injective_id)) (φ (e g))
  · rfl

def orthogonalRow (hg : d.b.full = false) (t a : ℕ) :
    Option (Row (factorGroup c × factorGroup d)) :=
  if h : d.S.rank = (dSource t a).rank then
    let φ := bothEven (Letters P.card) (dSource t a).K
    let e := (halfEquiv hp hf u).prodCongr
      (offEquiv (S := dSource t a) hg (Fintype.equivOfCardEq h))
    some ⟨_,φ.comp e.toMonoidHom,((starLine P.card).prod (dLine t a)).along φ both_injective⟩
  else none

theorem orthogonalRow_trace (hg : d.b.full = false) (t a : ℕ) :
    rowTrace (orthogonalRow hp hf u hg t a) = orthogonalTrace hp hf u hg t a := by
  unfold orthogonalRow orthogonalTrace
  split
  · next h =>
    funext g
    let φ := bothEven (Letters P.card) (dSource t a).K
    let e := (halfEquiv hp hf u).prodCongr
      (offEquiv (S := dSource t a) hg (Fintype.equivOfCardEq h))
    exact congrFun ((starLine P.card).through_product (dLine t a) φ both_injective) (φ (e g))
  · rfl

end BMSZ.Counting.Cartans
