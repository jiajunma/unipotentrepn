import CombUnipotent.Orbit.SpectralSign

/-! # Compatible gradings for Hermitian forms with a real structure -/

noncomputable section

namespace BMSZ.Orbit.Hermitian
open Module LinearMap SpectralSign
open scoped InnerProductSpace ComplexConjugate

/-- An involution giving a positive form, with the prescribed
commutation law under real or quaternionic conjugation. -/
structure Grading {V : Type*} [AddCommGroup V] [Module ℂ V]
    (Q : Hermitian V) (J : V →ₗ⋆[ℂ] V) (d : ℂ) where
  S : Module.End ℂ V
  square : ∀ x, S (S x) = x
  isometry : ∀ x y, Q.B (S x) (S y) = Q.B x y
  conjugation : ∀ x, S (J x) = d • J (S x)
  positive : ∀ x, x ≠ 0 → 0 < (Q.B (S x) x).re

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {Q : Hermitian V} {J : V →ₗ⋆[ℂ] V} {d : ℂ}

/-- Use the spectral sign for the chosen positive definite metric.
J preserves the two grading spaces when d=1 and
interchanges them when d=-1. -/
theorem grading_exists (hn : ∀ x, (∀ y, Q.B x y = 0) → x = 0) (hd : d = 1 ∨ d = -1)
    (hj : Function.Surjective J) (hi : ∀ x y, ⟪J x,J y⟫_ℂ = conj ⟪x,y⟫_ℂ)
    (hq : ∀ x y, Q.B (J x) (J y) = d * conj (Q.B x y)) : Nonempty (Grading Q J d) := by
  obtain ⟨A,h⟩ := Q.represent
  let b := h.symmetric.eigenvectorBasis rfl
  let w := h.symmetric.eigenvalues rfl
  have he (i : Fin (finrank ℂ V)) : A (b i) = (w i : ℂ) • b i :=
    h.symmetric.apply_eigenvectorBasis rfl i
  have ha : Diagonal b w A := by
    intro x i
    rw [← h.symmetric (b i) x,he,inner_smul_left,Complex.conj_ofReal]
  have hw (i) : w i ≠ 0 := by
    intro hz
    have hne : b i ≠ 0 := b.orthonormal.ne_zero i
    apply hne
    apply h.injective hn
    rw [he,hz,Complex.ofReal_zero,zero_smul,map_zero]
  refine ⟨op b w,involutive b w,?_,conjugation b w ha he hw hd (h.commute hj hi hq),?_⟩
  · intro x y
    rw [← h,← h,commute b w ha,SpectralSign.unitary]
  · intro x hx
    rw [← h]
    exact positive b w ha hw hx

end BMSZ.Orbit.Hermitian
