import CombUnipotent.CellSum.Fibre

/-! # The Cartan multiplicity sum on the computed cell of (7.2) -/

noncomputable section

namespace BMSZ.Counting.CellSum
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols
variable {xs ys : DualPart} {s : Kind} {i : Branch} {z : Signs}

def Fibre (h : DualOrbit xs (root s)) (i : Branch) (z : Signs)
    (u : DirectSupport h i) : Type :=
  if Fits xs s z then
    term (badDiagram h) s i (goodBranch (good xs s)) (selectedPair _ _ ((cell h i).symm u))
      (reduced xs s z)
  else Empty

def totalEquiv (h : DualOrbit xs (root s)) (i : Branch) (z : Signs) :
    (Σ u, Fibre h i z u) ≃ CartanSum h z i := by
  refine (Equiv.sigmaCongrLeft (β := Fibre h i z) (cell h i)).symm.trans ?_
  by_cases hf : Fits xs s z
  · rw [CartanSum, ite_eq_left hf]
    simp only [Fibre, ite_eq_left hf, Equiv.symm_apply_apply]
    exact regroup _ _ _ _ _ _
  · rw [CartanSum, ite_eq_right hf]
    have : IsEmpty (Σ k, Fibre h i z (cell h i k)) := by
      simp only [Fibre, ite_eq_right hf]
      infer_instance
    exact Equiv.equivEmpty _

instance supportFinite (h : DualOrbit xs (root s)) (i : Branch) : Finite (DirectSupport h i) :=
  Finite.of_equiv _ (cell h i)

instance fibreFinite (h : DualOrbit xs (root s)) (i : Branch) (z : Signs)
    (u : DirectSupport h i) : Finite (Fibre h i z u) := by
  have := cartan_finite h z i
  exact Finite.of_injective (fun x ↦ totalEquiv h i z ⟨u,x⟩)
    (fun x y he ↦ by simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using
      (totalEquiv h i z).injective he)

def mult (h : DualOrbit xs (root s)) (i : Branch) (z : Signs)
    (u : DirectSupport h i) := Nat.card (Fibre h i z u)

theorem sum_eq (h : DualOrbit xs (root s)) (i : Branch) (z : Signs)
    [Fintype (DirectSupport h i)] :
    (∑ u, mult h i z u) = count xs s z i := by
  rw [show (∑ u, mult h i z u) = Nat.card (Σ u, Fibre h i z u) by
        exact (Nat.card_sigma (β := Fibre h i z)).symm, Nat.card_congr (totalEquiv h i z),
        cartan_count]

end BMSZ.Counting.CellSum
