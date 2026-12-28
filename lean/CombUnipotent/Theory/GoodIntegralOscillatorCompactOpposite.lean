import CombUnipotent.Theory.GoodIntegralOscillatorCompactGap

/-! # Duality of the shifted paired highest weights -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew.Compact.Casimir
open Pf

variable {n : ℕ} {x y : Fin n → ℤ} {p q : Poly (Slot (Fin n))}

def mirror (x : Fin n → ℤ) (i : Fin n) : ℤ := 2 * (n:ℤ) - x i.rev

theorem twice (x : Fin n → ℤ) : mirror (mirror x) = x := by
  funext i
  simp [mirror]

theorem order (h : Antitone x) : Antitone (mirror x) := by
  intro i j he
  exact sub_le_sub_left (h (Fin.rev_le_rev.mpr he)) _

variable {i : Fin n} (h : Adjacent x y i)

include h

theorem reversed : Adjacent (mirror y) (mirror x) i.rev := by
  refine ⟨order h.high,order h.low,?_,?_⟩
  · rw [mirror,mirror,Fin.rev_rev,h.move]
    ring
  intro j hj
  have he : j.rev ≠ i := fun e ↦ hj (by rw [← e,Fin.rev_rev])
  rw [mirror,mirror,h.same _ he]

theorem wall : mirror y i.rev - 2*i.rev.val = -(x i - 2*i.val - 1) := by
  rw [mirror,Fin.rev_rev,h.move,Fin.val_rev]
  omega

end Skew.Compact.Casimir
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
