import CombUnipotent.CellSum.Sum

/-! # Cartan multiplicities are independent of the metaplectic ordering -/

noncomputable section

namespace BMSZ.Counting.CellSum
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols
variable {xs ys : DualPart} {s : Kind} {i : Branch} {z : Signs}

/-- Expose both orderings rather than choosing one when the pair is asymmetric. -/
def evenOrder {a : Sym2 YoungDiagram} (p q : Orderings a) (i : Branch) (w : Signs) :
    EvenAt .M p.val.1 p.val.2 i w ≃ EvenAt .M q.val.1 q.val.2 i w :=
  (Equiv.sigmaCongrRight fun k ↦
    (orderTestEquiv (datum .M k) p i).trans
      (orderTestEquiv (datum .M k) q i).symm).subtypeEquiv (fun _ ↦ Iff.rfl)

/-- The original selection may be used instead of the particular one
chosen to construct the inverse of the cell parametrization. -/
def atChoice (μ : YoungDiagram) (ys : DualPart) (s : Kind) (i j : Branch)
    (u : Selected ys (root s)) (w : Signs) :
    term μ s i j (selectedPair ys s (keyOf ys s u)) w ≃
      term μ s i j (shapes ys (root s) u.val) w := by
  cases s with
  | M =>
    let a := keyOf ys .M u
    exact Equiv.prodCongr (Equiv.refl (BadTerms μ .M))
      (evenOrder (representative a) ⟨shapes ys .M u.val,rfl⟩ j w)
  | _ => exact Equiv.refl _

def summand (h : DualOrbit xs (root s)) (i : Branch) (z : Signs)
    (u : Selected (good xs s) (root s)) : Type :=
  if Fits xs s z then
    term (badDiagram h) s i (goodBranch (good xs s))
      (shapes (good xs s) (root s) u.val) (reduced xs s z)
  else Empty

def fibreAt (h : DualOrbit xs (root s)) (i : Branch) (z : Signs)
    (u : Selected (good xs s) (root s)) :
    Fibre h i z (directCell h i (Quotient.mk _ u)) ≃ summand h i z u := by
  rw [← cell_selected, Fibre, Equiv.symm_apply_apply, summand]
  split
  · exact atChoice _ _ _ _ _ _ _
  · exact Equiv.refl _

theorem mult_selected (h : DualOrbit xs (root s)) (i : Branch) (z : Signs)
    (u : Selected (good xs s) (root s)) :
    mult h i z (directCell h i (Quotient.mk _ u)) = Nat.card (summand h i z u) :=
  Nat.card_congr (fibreAt h i z u)

theorem same_card (h : DualOrbit xs (root s)) (i : Branch) (z : Signs)
    (u v : Selected (good xs s) (root s)) (hr : Related u v) :
    Nat.card (summand h i z u) = Nat.card (summand h i z v) := by
  rw [← mult_selected, ← mult_selected, ← cell_selected, ← cell_selected,
    (key_eq (ys := good xs s) h.good u v).mpr hr]

/-- The Cartan calculation may be supplied selection by selection.
A comparison at one representative also proves all the others. -/
theorem compare_iff (h : DualOrbit xs (root s)) (i : Branch) (z : Signs)
    (m : DirectSupport h i → ℕ) :
    (∀ u, m (directCell h i (Quotient.mk _ u)) = Nat.card (summand h i z u)) ↔
      m = mult h i z := by
  constructor
  · intro hm
    funext v
    obtain ⟨a,rfl⟩ := (directCell h i).surjective v
    obtain ⟨u,rfl⟩ := Quotient.exists_rep a
    exact (hm u).trans (mult_selected h i z u).symm
  · rintro rfl
    exact mult_selected h i z

end BMSZ.Counting.CellSum
