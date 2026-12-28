import CombUnipotent.Theory.GoodIntegralOscillatorCompactDominant

/-! # Common determinant shifts for adjacent integral compact labels -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew.Compact
open Pf

variable {n : ℕ} {x y : Fin n → ℤ} {p q : Poly (Slot (Fin n))}

structure Adjacent (x y : Fin n → ℤ) (i : Fin n) : Prop where
  low : Antitone x
  high : Antitone y
  move : y i = x i + 1
  same : ∀ j, j ≠ i → y j = x j

def liftWeight (x : Fin n → ℤ) (a : ℤ) (i : Fin n) : ℤ := x i + a

variable {i : Fin n} (h : Adjacent x y i)

def under (x : Fin n → ℤ) (i : Fin n) (a : ℤ) (j : Fin n) :=
  x j + a - column n i.val j

include h

theorem Adjacent.lower (a : ℤ) : Antitone (under x i a) := by
  intro j k hj
  have h₁ := h.low hj
  simp only [under,column]
  split <;> split <;> try omega
  have hj' : j ≠ i := by omega
  have h₂ := h.high (show j ≤ i by omega)
  have h₃ := h.low (show i ≤ k by omega)
  rw [h.same j hj',h.move] at h₂
  omega

theorem Adjacent.upper (a : ℤ) :
    column n (i.val+1) + under x i a = liftWeight y a := by
  funext j
  rw [Pi.add_apply,under,liftWeight,column,column]
  by_cases he : j = i
  · rw [he,h.move]; split <;> split <;> omega
  rw [h.same j he]
  split <;> split <;> omega

omit h in
theorem recover (x : Fin n → ℤ) (i : Fin n) (a : ℤ) :
    column n i.val + under x i a = liftWeight x a := by
  funext j
  rw [Pi.add_apply,under,liftWeight]
  omega

end Skew.Compact
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
