import CombUnipotent.CountingProof.CoordinateBasis
import CombUnipotent.CountingProof.CartanConjugacy

/-! # Integral coordinates for diagonal elements and half-neutral classes
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

variable {r m n : ℕ} {f g : Family} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {D : Model r f V}

/-- The actual Cartan element with the given doubled coordinates. -/
def CartanFrame.element (F : CartanFrame D) (z : Fin r → ℤ) : lie D :=
  match F with
  | .linear hl a =>
    ⟨a.constr ℂ (fun i ↦ (z i : ℂ) • a i), by rw [lie_linear D hl]; trivial⟩
  | .paired _ a ha =>
    ⟨a.constr ℂ (fun i ↦ (pairedWeight z i : ℂ) • a i),
      (mem_lie D _).mpr (skew_by_basis D.B a (pairedWeight z)
        (paired_opposite D.B a _ ha z))⟩

theorem CartanFrame.diagonal_element (F : CartanFrame D) (z : Fin r → ℤ) :
    F.Diagonal (F.element z).val 1 z := by
  cases F <;> simp [CartanFrame.Diagonal, CartanFrame.element]

/-- A list represents the class when its half-diagonal belongs to
the adjoint orbit of the given half-neutral element. -/
def Represents (A : Triple D) (F : CartanFrame D) (z : Fin r → ℤ) : Prop :=
  Conjugate ((2 : ℂ)⁻¹ • A.H) ((2 : ℂ)⁻¹ • F.element z)

theorem represents_iff (A : Triple D) {F G : CartanFrame D} (hc : F.Compatible G)
    {x : Fin r → ℤ} (hx : F.Diagonal A.H.val 1 x) (y : Fin r → ℤ) :
    Represents A G y ↔ Roots.Conjugate (ambient f) x y := by
  rw [Represents, conjugate_smul_iff (by norm_num : (2 : ℂ)⁻¹ ≠ 0)]
  exact cartan_conjugate_iff (X := A.H) (Y := G.element y) F G hc x y hx (G.diagonal_element y)

end BMSZ.Counting.DualGroup
