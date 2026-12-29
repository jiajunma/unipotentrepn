import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # Extend the slice map by a commuting scalar
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Polynomial
open scoped Classical

theorem polynomial_operator {k B R : Type}
    [Field k] [CommRing B] [Algebra k B] [Ring R] [Algebra k R]
    (ι : B →ₐ[k] R) (a : R) (ha : ∀ b, Commute (ι b) a) :
  ∃ u : B[X] →ₐ[k] R, (∀ b, u (C b) = ι b) ∧ u X = a := by
  refine ⟨{ Polynomial.eval₂RingHom' ι.toRingHom a ha with
    commutes' := ?_ }, ?_, ?_⟩
  · intro r
    change Polynomial.eval₂ ι.toRingHom a
      (Polynomial.C (algebraMap k B r)) = algebraMap k R r
    rw [Polynomial.eval₂_C]
    exact ι.commutes r
  · intro b
    change Polynomial.eval₂ ι.toRingHom a (Polynomial.C b) = ι b
    rw [Polynomial.eval₂_C]
    rfl
  · change Polynomial.eval₂ ι.toRingHom a Polynomial.X = a
    rw [Polynomial.eval₂_X]

end BMSZ.AC.Rees
