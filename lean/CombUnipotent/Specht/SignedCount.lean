import CombUnipotent.Specht.CartanSignatures

/-! # From ordered inducing multiplicities to the six signature counts -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open Analysis (Kind)
open DualPart DualPart.Weyl Orbit
variable {xs : DualPart} {s : Kind} {γ : RootType}

abbrev BadTerms (P : YoungDiagram) (s : Kind) :=
  Indices .absent (badRows s) (Bad.half P true) (Bad.half P false)

def badPaths (P : YoungDiagram) (s : Kind) : BadTerms P s ≃ Pieri.BadPath P s :=
  (termsEquiv _ _ _ _).trans (badTables _ _)

abbrev SelectedTerms (xs : DualPart) (γ : RootType) (z : Signs) :=
  Σ w : Selected xs γ, OrderedAt γ (Pieri.L xs γ w.val) (Pieri.R xs γ w.val) z

def selectedPaths (xs : DualPart) (γ : RootType) (z : Signs) :
    SelectedTerms xs γ z ≃ Pieri.SelectedAt xs γ z :=
  Equiv.sigmaCongrRight (fun _ ↦ orderedPaths _ _ _ _)

abbrev ClassTerms (xs : DualPart) (z : Signs) :=
  Σ a : Classes xs, Σ p : Orderings a.val, OrderedAt .M p.val.1 p.val.2 z

def classPaths (xs : DualPart) (z : Signs) : ClassTerms xs z ≃ Pieri.OverClasses xs z :=
  Equiv.sigmaCongrRight (fun _ ↦ Equiv.sigmaCongrRight (fun _ ↦ orderedPaths _ _ _ _))

abbrev Symplectic (xs : DualPart) :=
  Σ w : Selected xs .C, Indices (.same true) .absent (Pieri.L xs .C w.val) (Pieri.R xs .C w.val)
abbrev Orthogonal (xs : DualPart) :=
  Σ w : Selected xs .D, Indices (.across false) .absent (Pieri.L xs .D w.val) (Pieri.R xs .D w.val)

def symplecticPaths (xs : DualPart) : Symplectic xs ≃ Pieri.AllC xs :=
  Equiv.sigmaCongrRight fun _ ↦ (termsEquiv _ _ _ _).trans (symplecticTables _ _)

def orthogonalPaths (xs : DualPart) : Orthogonal xs ≃ Pieri.AllD xs :=
  Equiv.sigmaCongrRight fun _ ↦ (termsEquiv _ _ _ _).trans (orthogonalTables _ _)

/-- Ordered labels after the index-two reduction. The cut for a
symmetric-group factor is summed in the multiplicity itself. -/
def GoodTerms (xs : DualPart) (s : Kind) (z : Signs) : Type :=
  match s with
  | .B => SelectedTerms xs .Bplus z ⊕ SelectedTerms xs .Bminus z
  | .C => SelectedTerms xs .C z
  | .D => SelectedTerms xs .D z
  | .M => ClassTerms xs z
  | .Cstar => {x : Symplectic xs // signStarC x.2.1 = z}
  | .Dstar => {x : Orthogonal xs // signStarD x.2.1 = z}

def goodPaths (xs : DualPart) (s : Kind) (z : Signs) :
    GoodTerms xs s z ≃ Pieri.Good xs s z :=
  match s with
  | .B => Equiv.sumCongr (selectedPaths _ _ _) (selectedPaths _ _ _)
  | .C | .D => selectedPaths _ _ _
  | .M => classPaths _ _
  | .Cstar => (symplecticPaths xs).subtypeEquiv fun x ↦ by
      have h := sign_starC (termsEquiv _ _ _ _ x.2)
      rw [terms_sizes] at h
      exact iff_of_eq (congrArg (· = z) h)
  | .Dstar => (orthogonalPaths xs).subtypeEquiv fun x ↦ by
      have h := sign_starD (termsEquiv _ _ _ _ x.2)
      rw [terms_sizes] at h
      exact iff_of_eq (congrArg (· = z) h)

def Terms (h : DualOrbit xs (root s)) (z : Signs) (i : Branch) :=
  if Relevant xs s z i then
    BadTerms (badDiagram h) s × GoodTerms (good xs s) s (reduced xs s z)
  else Empty

def allPaths (h : DualOrbit xs (root s)) (z : Signs) (i : Branch) :
    Terms h z i ≃ Pieri.Indices h z i := by
  unfold Terms Pieri.Indices
  split
  · exact Equiv.prodCongr (badPaths _ _) (goodPaths _ _ _)
  · exact Equiv.refl _

/-- The sum of products of signed-group multiplicities at the
ordered labels after the reduction of Section 8.4. -/
theorem signed_count (h : DualOrbit xs (root s)) (z : Signs) (i : Branch) :
    Nat.card (Terms h z i) = count xs s z i :=
  (Nat.card_congr (allPaths h z i)).trans (Pieri.card_indices h z i)

theorem signed_eval (h : DualOrbit xs (root s)) {z : Signs} (hz : Form xs s z) (i : Branch) :
    count? xs s z i = some (Nat.card (Terms h z i)) := by
  rw [count?,ite_eq_left ⟨h,hz⟩,signed_count]

end BMSZ.Counting.Wreath
