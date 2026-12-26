import CombUnipotent.CellSum.Keys

/-! # One Cartan multiplicity at a fixed good label -/

noncomputable section

namespace BMSZ.Counting.CellSum
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols
variable {xs ys : DualPart} {s : Kind} {i : Branch} {z : Signs}

abbrev BTerm (γ : RootType) (p : Pair) (w : Signs) :=
  {x : Σ k : Parameters .Bplus,
    Fin ((BSource k.1 k.2.2 k.2.1.1 k.2.1.2).mult p.1 p.2) //
    (if γ = .Bplus then classicalSign .Bplus x.1 else classicalSign .Bminus x.1) = w}

abbrev CStarTerm (μ : YoungDiagram) (i : Branch) (p : Pair) (w : Signs) :=
  {x : Σ k : Sizes (.same true) .absent, Fin (C_test (dPartition μ) i (cDatum k) p.1 p.2) //
    signStarC x.1 = w}

abbrev DStarTerm (μ : YoungDiagram) (i : Branch) (p : Pair) (w : Signs) :=
  {x : Σ k : Sizes (.across false) .absent, Fin (D_test (dPartition μ) i k.1 k.2.1 p.1 p.2) //
    signStarD x.1 = w}

/-- The term attached to one label, with the bad and good orientations
kept separate. Both choices of the last B coordinate belong to this term. -/
def term (μ : YoungDiagram) (s : Kind) (i j : Branch) (p : Pair) (w : Signs) : Type :=
  match s with
  | .B => BadTerms μ .B × (BTerm .Bplus p w ⊕ BTerm .Bminus p w)
  | .C => DiagonalTerms μ .C i × OrderedAt .C p.1 p.2 w
  | .D => DiagonalTerms μ .D i × EvenAt .D p.1 p.2 j w
  | .M => BadTerms μ .M × EvenAt .M p.1 p.2 j w
  | .Cstar => CStarTerm μ i p w
  | .Dstar => DStarTerm μ i p w

def filtered {K : Type} (f g : K → ℕ) (P : K → Prop) (he : ∀ k, f k = g k) :
    {x : Σ k, Fin (f k) // P x.1} ≃ {x : Σ k, Fin (g k) // P x.1} :=
  (Equiv.sigmaCongrRight fun k ↦ finCongr (he k)).subtypeEquiv fun _ ↦ Iff.rfl

theorem change_test (S : Source) (p : Pair) (i j : Branch) :
    S.evenTest p.1 p.2 i = S.evenTest p.1 p.2 j :=
  (S.even_test_eq _ _ i).trans (S.even_test_eq _ _ j).symm

def changeBranch (γ : RootType) (p : Pair) (i j : Branch) (w : Signs) :
    EvenAt γ p.1 p.2 i w ≃ EvenAt γ p.1 p.2 j w :=
  filtered (fun k ↦ (datum γ k).evenTest p.1 p.2 i) (fun k ↦ (datum γ k).evenTest p.1 p.2 j)
    (fun k ↦ classicalSign γ k = w) (fun k ↦ change_test (datum γ k) p i j)

def commonLeft {A K : Type} (F : K → Type) :
    (Σ k, A × F k) ≃ A × (Σ k, F k) where
  toFun x := (x.2.1, ⟨x.1, x.2.2⟩)
  invFun x := ⟨x.2.1, x.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def regroup (μ : YoungDiagram) (ys : DualPart) (s : Kind) (i j : Branch) (w : Signs) :
    (Σ k : Key ys s, term μ s i j (selectedPair ys s k) w) ≃ CartanTerms μ ys s w i := by
  cases s with
  | B =>
    let F := fun γ (k : Selected ys .Bplus) ↦ BTerm γ (shapes ys .Bplus k.val) w
    exact (commonLeft (fun k ↦ F .Bplus k ⊕ F .Bminus k)).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.sigmaSumDistrib (F .Bplus) (F .Bminus)))
  | C =>
    exact commonLeft (fun k : Selected ys .C ↦
      OrderedAt .C (Pieri.L ys .C k.val) (Pieri.R ys .C k.val) w)
  | D =>
    let F := fun k : Selected ys .D ↦ shapes ys .D k.val
    exact (commonLeft (fun k ↦ EvenAt .D (F k).1 (F k).2 j w)).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.sigmaCongrRight fun k ↦ changeBranch .D (F k) j i w))
  | M =>
    let F := fun k : Classes ys ↦ (representative k).val
    exact (commonLeft (fun k ↦ EvenAt .M (F k).1 (F k).2 j w)).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.sigmaCongrRight fun k ↦ changeBranch .M (F k) j i w))
  | Cstar | Dstar =>
    exact
      { toFun := fun x ↦ ⟨⟨x.1,x.2.val⟩,x.2.prop⟩
        invFun := fun x ↦ ⟨x.val.1,⟨x.val.2,x.prop⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }

end BMSZ.Counting.CellSum
