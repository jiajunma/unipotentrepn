import CombUnipotent.Theory.JAMSWeightSplit
import Mathlib.Data.List.GetD

/-! # The half-neutral functional on the original matrix Cartan -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open Module Finset

/-- A diagonal evaluation on the specified Cartan, in the original column order. -/
def cartanCoordinate (f : Family) {n : ℕ} (i : Fin n) :
    Module.Dual ℂ (matrixDiagonal f n) where
  toFun H := H.val.val i i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The entries of the list are twice the Harish-Chandra coordinates. -/
def neutralFunctional (f : Family) (n : ℕ) (l : List ℤ) :
    Module.Dual ℂ (matrixDiagonal f n) :=
  ∑ i : Fin n, if i.val < n / 2 then
    ((l.getD i.val 0 : ℂ) / 2) • cartanCoordinate f i else 0

/-- Extend the leading coordinates by zero before subtracting their reflection. -/
def leadingPart {n : ℕ} (d : Fin n → ℂ) (i : Fin n) : ℂ :=
  if i.val < n / 2 then d i else 0

end BMSZ.Theory.Paper.JAMS.Family
