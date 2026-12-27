import CombUnipotent.Cartans.RealFrameQEquivariance
import CombUnipotent.Cartans.RealMatrixSpReading

/-! # The two actual quaternionic Cartan models -/

noncomputable section

namespace BMSZ.Counting.CartanQ.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open RealMatrix Standard Regular
open CartanB.Langlands.Chamber (Plane)
variable {t s r n : ℕ} {T K L B G : Type} [Group L]

structure Model (T K L : Type) [Group L] (t s r : ℕ) where
  axial : Bool
  base : Chart t s r (Fin 0)
  a : T ≃ Fin t
  b : K ≃ Plane s r
  φ : L →* SignedPerm K
  W : FiniteWeyl base (H (Fin t) × L)
  incl : ∀ g, W.incl g = Q.embed t b (realMap _ φ g)
  covariant : ∀ {n : ℕ} (o : I t s r ≃ Fin n) (g : H (Fin t) × L),
    Covariant axial (fromSpace axial o base) (W.incl g)

def modelC (a : T ≃ Fin t) (s r : ℕ) : Model T (Plane s r) (CompactC s r) t s r where
  axial := true
  base := Chart.quatSympl t s r
  a := a
  b := Equiv.refl _
  φ := Roots.blocks
  W := FiniteWeyl.qsp t s r
  incl _ := rfl
  covariant := covariant_C

def modelD (a : T ≃ Fin t) (s : ℕ) : Model T (Fin s) (Perm (Fin s)) t s 0 where
  axial := false
  base := Chart.quatOrth t s
  a := a
  b := Q.only s
  φ := permute
  W := FiniteWeyl.qso t s
  incl _ := rfl
  covariant := covariant_D

namespace Model

variable (M : Model T K L t s r) (e : B ⊕ G ≃ Axis T K) (o : I t s r ≃ Fin n)

def source := e.trans (pad M.a M.b)

def roots := fromSpace M.axial o M.base

abbrev family := Param M.axial (M.source e) (M.roots o)

theorem lines (g : H (Fin t) × L) : Lines.RealLines (Lines.onLines (M.W.incl g)) :=
  ((M.base.allowed_iff _).mp (M.W.allowed g)).2.1

theorem transport (v w : SignedPerm (Axis T K)) (u : CartanSp.Cross B G) (g : H T × L) :
    chart M.a M.b w * block (M.source e) u = M.W.incl (move M.a g) * chart M.a M.b v ↔
      w * block e u = realMap _ M.φ g * v := by
  rw [M.incl]
  exact returns_iff _ _ _ _ _ _ _ _

end Model

end BMSZ.Counting.CartanQ.Langlands
