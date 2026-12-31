import CombUnipotent.Unitary.WittForm
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! # From a pair of Witt frames to the signature coordinates

The first and last frames have pairing one. We use the sum of the two
signature coordinates and half their difference as inverse coordinates.
There is no square root choice and the phase coordinate remains unchanged.
-/

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature

/-- Insert the same number of positive and negative directions. -/
def enlarged (m : ℕ) (g : GroupLabel) : GroupLabel :=
  (g.1, m + g.2.1, m + g.2.2)

/-- The signature coordinates of two outer vectors and a residual vector. -/
def inSignature (m : ℕ) (g : GroupLabel) (a : OuterVec m) (x : V g)
    (b : OuterVec m) : V (enlarged m g) :=
  Sum.elim (Fin.append a (fun i ↦ x (.inl i))) (Fin.append b (fun j ↦ x (.inr j)))

/-- The first coordinate in each hyperbolic plane. -/
def framePlus (u w : ℂ) : ℂ := u / 2 + w

/-- The second coordinate in each hyperbolic plane. -/
def frameMinus (u w : ℂ) : ℂ := u / 2 - w

/-- The matrix of the frame on vectors, written in the two signatures. -/
def frameMap (m : ℕ) (g : GroupLabel) (x : WittVec m g) : V (enlarged m g) :=
  inSignature m g (fun i ↦ framePlus (x.1 i) (x.2.2 i)) x.2.1
    (fun i ↦ frameMinus (x.1 i) (x.2.2 i))

/-- Recover the two Witt components and the residual Hermitian coordinates. -/
def readFrame (m : ℕ) (g : GroupLabel) (y : V (enlarged m g)) : WittVec m g :=
  (fun i ↦ y (.inl (Fin.castAdd g.2.1 i)) + y (.inr (Fin.castAdd g.2.2 i)),
   Sum.elim (fun j ↦ y (.inl (Fin.natAdd m j))) (fun j ↦ y (.inr (Fin.natAdd m j))),
   fun i ↦ (y (.inl (Fin.castAdd g.2.1 i)) - y (.inr (Fin.castAdd g.2.2 i))) / 2)

end BMSZ.TypeA.Induction.Hermitian
