import CombUnipotent.Symmetric.MarkedCrossWeight
import CombUnipotent.Cartans.RealParameterTwist

/-!
# Cross action on ordinary families before passage to conjugacy classes

A change of ordering shifts the base point of the family in the physical
lattice. Evaluation at an abstract translation uses the new ordering too.
-/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Roots RealTorus

variable {n p : ℕ} {x : Marked n} {u : Bool} {C : Fin n → Fin n → Prop}
  {w : Fin n → ℤ} {a b c : S n}

theorem offset_weight (hw : Coset p w) (β : Fin n → ℤ) :
    translateWeight (x.baseWeight u C w a) (x.offset u C w a b + β) =
      translateWeight (x.baseWeight u C w b) β := by
  funext i
  simp only [translateWeight, Pi.add_apply]
  have := x.offset_spec u C w a b hw i
  omega

theorem exponent_at (x : Marked n) (u : Bool) (C : Fin n → Fin n → Prop)
    (w : Fin n → ℤ) (a b : S n) (ν : Fin n → ℤ) :
    arrange a ν + x.crossExponent u C w a b ν = x.offset u C w a b + arrange b ν := by
  unfold crossExponent
  abel

/-- Agreement with the displacement used on the hyperbolic torus. -/
theorem Layout.cross_displacement {t s r : ℕ} {A : Type} (e : x.Layout u t s r A)
    (C : Fin n → Fin n → Prop) (w : Fin n → ℤ) (a b : S n) (ν : Fin n → ℤ) :
    e.weight (x.crossExponent u C w a b ν) =
      displacement (e.weight.toAddMonoidHom.comp (arrange a).toAddMonoidHom)
        (e.weight.toAddMonoidHom.comp (arrange b).toAddMonoidHom)
        (e.weight (x.offset u C w a b)) ν := by
  rw [crossExponent, map_sub, map_add]
  rfl

namespace Ordinary

def cross (hw : Coset p w) (b : S n) (γ : x.Ordinary u (x.baseWeight u C w a)) :
    x.Ordinary u (x.baseWeight u C w b) where
  atWeight β := γ.atWeight (x.offset u C w a b + β)
  translated ν β := by rw [← add_assoc, γ.translated]
  differential β := by
    have hd := γ.differential (x.offset u C w a b + β)
    rw [offset_weight hw] at hd
    exact hd

theorem cross_formula (hw : Coset p w) (b : S n) (γ : x.Ordinary u (x.baseWeight u C w a))
    (ν : Fin n → ℤ) :
    (cross hw b γ).atWeight (arrange b ν) =
      γ.atWeight (arrange a ν) * x.latticeChar u (x.crossExponent u C w a b ν) := by
  rw [← γ.translated, exponent_at]
  rfl

theorem cross_self (hw : Coset p w) (γ : x.Ordinary u (x.baseWeight u C w a)) :
    cross hw a γ = γ := by
  apply Ordinary.ext
  intro ν z
  simp [cross, offset_self]

theorem cross_mul (hw : Coset p w) (b c : S n) (γ : x.Ordinary u (x.baseWeight u C w a)) :
    cross hw c (cross hw b γ) = cross hw c γ := by
  apply Ordinary.ext
  intro ν z
  simp only [cross, ← add_assoc, x.offset_add u C w a b c hw]

end Ordinary

end BMSZ.Counting.Symmetric.Marked
