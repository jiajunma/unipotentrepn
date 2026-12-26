import CombUnipotent.Specht.StripMultiplicity

/-! # Pairing the two Young lattice expansions in Counting (8.16) -/

noncomputable section

namespace BMSZ.Counting.Pieri
open OAI.Saxl Finset
open scoped Classical
variable {P Q : YoungDiagram}

open Analysis (Kind)
open DualPart DualPart.Weyl Orbit
variable {xs : DualPart} {s : Kind} {γ : RootType} {f g : DRCSymbol → Prop}

def Terms.accepts (t : Terms) (P : YoungDiagram) (f : DRCSymbol → Prop) :=
  (¬f .s → t.s = t.dot) ∧ (¬f .r → t.r = t.s) ∧
  (¬f .c → t.c = t.r) ∧ (¬f .d → P = t.c)

abbrev Line (P : YoungDiagram) (f : DRCSymbol → Prop) :=
  {x : Series P // x.1.accepts P f}

/-- Sum over all common base diagrams and all intermediate diagrams,
using the products of actual Hom dimensions on the two sides. -/
abbrev ProductTerms (P Q : YoungDiagram) (f g : DRCSymbol → Prop) :=
  {x : Line P f × Line Q g // x.1.val.1.dot = x.2.val.1.dot}

def reduceLine (P : YoungDiagram) (f : DRCSymbol → Prop) : Line P f ≃ Legal P f :=
  Equiv.subtypeEquiv (series P) fun _ ↦ Iff.rfl

def reduceTerms : ProductTerms P Q f g ≃ Path P Q f g :=
  (Equiv.subtypeEquiv (Equiv.prodCongr (reduceLine P f) (reduceLine Q g))
    (p := fun x ↦ x.1.val.1.dot = x.2.val.1.dot)
    (q := fun x ↦ x.1.val.dot = x.2.val.dot) fun _ ↦ Iff.rfl).trans twoSides.symm

abbrev WeightedAt (γ : RootType) (p : Pair) (z : Signs) :=
  {t : ProductTerms p.1 p.2 (DRCSymbol.allowed γ .L) (DRCSymbol.allowed γ .R) //
    signature (reduceTerms t) = z}

def reduceAt (γ : RootType) (p : Pair) (z : Signs) : WeightedAt γ p z ≃ OrdinaryAt γ p z :=
  Equiv.subtypeEquiv reduceTerms fun _ ↦ Iff.rfl

abbrev WeightedSelected (xs : DualPart) (γ : RootType) (z : Signs) :=
  Σ u : Selected xs γ, WeightedAt γ (shapes xs γ u.val) z

def reduceSelected (xs : DualPart) (γ : RootType) (z : Signs) :
    WeightedSelected xs γ z ≃ SelectedAt xs γ z :=
  Equiv.sigmaCongrRight fun _ ↦ reduceAt γ _ z

abbrev WeightedC (xs : DualPart) :=
  Σ u : Selected xs .C, ProductTerms (L xs .C u.val) (R xs .C u.val)
    (onlySR false false) (onlySR true true)
abbrev WeightedD (xs : DualPart) :=
  Σ u : Selected xs .D, ProductTerms (L xs .D u.val) (R xs .D u.val)
    (onlySR true false) (onlySR false true)

def reduceC (xs : DualPart) : WeightedC xs ≃ AllC xs := Equiv.sigmaCongrRight fun _ ↦ reduceTerms
def reduceD (xs : DualPart) : WeightedD xs ≃ AllD xs := Equiv.sigmaCongrRight fun _ ↦ reduceTerms

def weightedGood (xs : DualPart) (s : Kind) (z : Signs) : Type :=
  match s with
  | .B => WeightedSelected xs .Bplus z ⊕ WeightedSelected xs .Bminus z
  | .C => WeightedSelected xs .C z
  | .D => WeightedSelected xs .D z
  | .M => Σ a : Classes xs, Σ p : Orderings a.val, WeightedAt .M p.val z
  | .Cstar => {t : WeightedC xs // Pieri.signC (reduceC xs t).2 = z}
  | .Dstar => {t : WeightedD xs // signD (reduceD xs t).2 = z}

def reduceGood (xs : DualPart) (s : Kind) (z : Signs) :
    weightedGood xs s z ≃ Good xs s z :=
  match s with
  | .B => Equiv.sumCongr (reduceSelected _ _ _) (reduceSelected _ _ _)
  | .C | .D => reduceSelected _ _ _
  | .M => Equiv.sigmaCongrRight fun _ ↦ Equiv.sigmaCongrRight fun _ ↦ reduceAt _ _ _
  | .Cstar => Equiv.subtypeEquiv (reduceC xs) fun _ ↦ Iff.rfl
  | .Dstar => Equiv.subtypeEquiv (reduceD xs) fun _ ↦ Iff.rfl

abbrev weightedBad (P : YoungDiagram) (s : Kind) :=
  ProductTerms (Bad.half P true) (Bad.half P false)
    (onlyCD (Bad.odd s) (Bad.free s)) (onlyCD (Bad.rightC s) false)

def Weighted (h : DualOrbit xs (root s)) (z : Signs) (i : Branch) : Type :=
  if Relevant xs s z i then
    weightedBad (badDiagram h) s × weightedGood (good xs s) s (reduced xs s z)
  else Empty

def reduceWeights (h : DualOrbit xs (root s)) (z : Signs) (i : Branch) :
    Weighted h z i ≃ Indices h z i := by
  unfold Weighted Indices
  split
  · exact Equiv.prodCongr reduceTerms (reduceGood _ _ _)
  · exact Equiv.refl _

theorem weighted_count (h : DualOrbit xs (root s)) (z : Signs) (i : Branch) :
    Nat.card (Weighted h z i) = count xs s z i :=
  (Nat.card_congr (reduceWeights h z i)).trans (card_indices h z i)

end BMSZ.Counting.Pieri
