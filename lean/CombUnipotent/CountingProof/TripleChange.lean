import CombUnipotent.CountingProof.DualEquivariance
import CombUnipotent.CountingProof.DualTriple
import CombUnipotent.Orbit.JordanSimilarity

/-! # Transporting the three operators and the Jordan rows
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots BMSZ.Orbit
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {f : Family} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {D : Model n f V} {e : V ≃ₗ[ℂ] V}

def Triple.change (A : Triple D) (h : Coordinates D D e) : Triple D where
  H := changeLie h A.H
  E := changeLie h A.E
  F := changeLie h A.F
  ef := by rw [← (changeLie h).map_lie, A.ef]
  he := by rw [← (changeLie h).map_lie, A.he, map_smul]
  hf := by rw [← (changeLie h).map_lie, A.hf, map_smul]

theorem rows_change (h : Coordinates D D e) {X : lie D}
    {xs : DualPart} (hx : Rows X xs) :
  Rows (changeLie h X) xs := by
  refine ⟨hx.sorted, hx.positive, ?_⟩
  intro r
  exact (BMSZ.Orbit.Jordan.ranks_of_similar
    (T := X.val) (U := (changeLie h X).val) (f := e)
    (changeLie_apply h X) r).symm.trans (hx.ranks r)

end BMSZ.Counting.DualGroup
