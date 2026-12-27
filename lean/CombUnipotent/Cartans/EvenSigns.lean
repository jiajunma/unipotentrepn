import CombUnipotent.Cartans.EvenPoints

/-! # Imaginary directions with and without the axial roots -/

noncomputable section

namespace BMSZ.Counting.CartanD
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB CartanSp
open scoped Classical

open Cartans
variable {T A B G : Type} {s r : ℕ} {e : B ⊕ G ≃ Space T A (s+r)}

variable [Fintype T]

/-- Products over the compact roots $e_i\pm e_j$, including the roots joining
planes of opposite signature, and the sum root on each complex pair. -/
def signD (w : Normal T A s r) :=
  (∏ i, w.1.1.1.val.ε (i,false)) * compactSign (block finSumFinEquiv (w.1.2,w.2))

theorem signD_eq (w : Normal T A s r) :
    signD w = eta w.1.1.1 * (Wreath.factor true false w.1.2 * Wreath.factor true false w.2) := by
  rw [signD,compact_blocks,eta_apply]
  change _ * (ordinary true w.1.2.π * ordinary true w.2.π) = _ *
    (ordinary true w.1.2.π * 1 * (ordinary true w.2.π * 1))
  rw [mul_one,mul_one]

/-- The extra axial factors are present for the quaternionic symplectic group. -/
def sign (T A : Type) [Fintype T] (s r : ℕ) (axial : Bool) : Normal T A s r →* ℂ where
  toFun w := eta w.1.1.1 * (Wreath.factor true axial w.1.2 * Wreath.factor true axial w.2)
  map_one' := by simp
  map_mul' x y := by simp only [Prod.fst_mul,Prod.snd_mul,map_mul]; ring

theorem sign_D (w : Normal T A s r) : sign T A s r false w = signD w := (signD_eq w).symm

theorem sign_quat (w : Normal T A s r) : sign T A s r true w = imaginary w :=
  (imaginary_eq w).symm

theorem sign_sq (a : Bool) (w : Normal T A s r) :
    sign T A s r a w * sign T A s r a w = 1 := by
  cases a
  · rw [sign_D,signD,compact_sign,mul_mul_mul_comm]
    change _ * (ordinary true _ * ordinary true _) = _
    rw [ordinary_sq,mul_one,← prod_mul_distrib]
    simp [w.1.1.1.val.sq]
  · rw [sign_quat,imaginary_sq]

def Packet.orbitLine [Fintype B] [Fintype G] (v : Packet s r e) (a : Bool) :
    Line (Cross B G) where
  K := v.Stab
  incl := v.Stab.subtype
  inj := v.Stab.subtype_injective
  sign := (sign T A s r a).comp v.conjugate

end BMSZ.Counting.CartanD
