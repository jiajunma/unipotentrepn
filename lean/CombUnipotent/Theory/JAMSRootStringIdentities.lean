import Mathlib.Algebra.Lie.Sl2
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-! # Opposite roots and their finite strings of weights -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Highest
open Module

theorem diagonal_commute {n : ℕ} {A : Type} [Ring A] (X : Fin n → Fin n → A)
    (hr : ∀ a b i j, X a b * X i j - X i j * X a b =
      (if b = i then X a j else 0) - (if j = a then X i b else 0))
    (i j : Fin n) :
    X i i * X j j = X j j * X i i := by
  by_cases h : i = j
  · subst h
    rfl
  · exact sub_eq_zero.mp (by simpa [h, Ne.symm h] using hr i i j j)

theorem opposite_roots {n : ℕ} {A : Type} [Ring A] (X : Fin n → Fin n → A)
    (hr : ∀ a b i j, X a b * X i j - X i j * X a b =
      (if b = i then X a j else 0) - (if j = a then X i b else 0))
    (i j : Fin n) :
    X i j * X j i - X j i * X i j = X i i - X j j := by simpa using hr i j j i

theorem paired_product {V : Type} [AddCommGroup V] [Module ℂ V] (H E F : Module.End ℂ V)
    (v : V) (μ : ℂ) (hd : H v = μ • v) (hu : E v = 0) (hb : E * F - F * E = H) :
    E (F v) + F (E v) = μ • v := by
  have h := congrArg (fun f : Module.End ℂ V => f v) hb
  change E (F v) - F (E v) = H v at h
  rw [hd, hu, map_zero, sub_zero] at h
  rw [hu, map_zero, add_zero]
  exact h

end BMSZ.Theory.Paper.JAMS.Highest
