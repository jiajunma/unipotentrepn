import CombUnipotent.CountingProof.APaper
import CombUnipotent.CountingProof.AConditionsCount

/-! # Counting the literal type A assignments from the input rows -/

namespace BMSZ.TypeA.Paper
open Orbit

variable {xs g b : DualPart} {q cv : Bool} {z : Signs} {n : ℕ}

def glEquiv (q : Bool) (xs : DualPart) (hs : xs.SortedGE) :
    PAPGL q (diagram xs hs) ≃ GLPaint q xs hs := by
  cases q
  · exact papReal _
  · exact papQuat _

/-- An exact shape and the shifted signature of Theorem 2.15.
The two unitary labels use the same painting test. -/
def PAPMixed (cv : Bool) (xs : DualPart) (hs : xs.SortedGE) (z : Signs) : Type :=
  let p := required cv xs
  if Paired xs p then
    PAPShifted (diagram (parityRows xs p) (parityRows_sorted hs p)) (halfOther xs p).sum z
  else Empty

def uEquiv (cv : Bool) (xs : DualPart) (hs : xs.SortedGE) (z : Signs) :
    PAPMixed cv xs hs z ≃ UPaint cv xs hs z := by
  dsimp only [PAPMixed,UPaint]
  split
  · exact papShifted _ _ _
  · exact Equiv.refl _

/-- In the split case this equivalence uses any decomposition as in
(2.6), and goes directly from assignments on boxes to the list entries. -/
def splitEquiv (hv : ValidRows xs) (h : Split xs (required cv xs) g b) (z : Signs) :
    PAPShifted (diagram g h.sortedG) b.sum z ≃ ↥(unitaryList cv xs z).toFinset := by
  have hc : (diagram g h.sortedG).colLens = g := YoungDiagram.colLens_ofColLens (h.positive hv.2).1
  have he : unitaryList cv xs z = fixedList (diagram g h.sortedG).colLens b.sum z := by
    rw [hc,unitaryList_split hv.1 h]
  rw [he]
  exact (papShifted _ _ _).trans ((shiftedSigns _ _ _).trans (listEquiv _ _ _).symm)

def listPAPEquiv (hv : ValidRows xs) (cv : Bool) (z : Signs) :
    PAPMixed cv xs hv.1 z ≃ ↥(unitaryList cv xs z).toFinset := by
  dsimp only [PAPMixed]
  split
  · next h => exact splitEquiv hv (h.split hv.1) _
  · next h =>
    have hl : unitaryList cv xs z = [] := by simp [unitaryList,h]
    rw [hl,List.toFinset_nil]
    exact Equiv.equivOfIsEmpty _ _

theorem checked_GL :
    generalLinearCount? q xs = some n ↔
      ∃ h : GLInput q xs, Nat.card (PAPGL q (diagram xs h.1.1)) = n := by
  rw [generalLinearCount?_spec]
  exact exists_congr fun h ↦ by rw [Nat.card_congr (glEquiv q xs h.1.1)]

theorem checked_U :
    unitaryCount? cv xs z = some n ↔
      ∃ h : UInput xs z, Nat.card (PAPMixed cv xs h.1.1 z) = n := by
  rw [unitaryCount?_spec]
  exact exists_congr fun h ↦ by rw [Nat.card_congr (uEquiv cv xs h.1.1 z)]

end BMSZ.TypeA.Paper
