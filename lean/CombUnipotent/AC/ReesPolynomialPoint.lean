import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # The point over parameter zero
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Polynomial
open scoped Classical

theorem polynomial_point {k B : Type} [Field k] [CommRing B] [Algebra k B]
    (x : B →ₐ[k] k) :
  ∃ y : B[X] →ₐ[k] k, (∀ p, y p = x (p.eval 0)) ∧ y X = 0 := by
  refine ⟨x.comp ((Polynomial.aeval (0 : B)).restrictScalars k), ?_, ?_⟩
  · intro p
    rfl
  · change x (eval (0 : B) X) = 0
    rw [eval_X,map_zero]

end BMSZ.AC.Rees
