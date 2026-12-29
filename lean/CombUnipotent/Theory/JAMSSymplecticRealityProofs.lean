import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Abel

/-! # The signed real form and the two skew adjoints -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open Matrix
open scoped ComplexConjugate

theorem twisted_matrix_unit {ι : Type} [DecidableEq ι] (b : Equiv.Perm ι)
    (hb : ∀ i, b (b i) = i) (s : ι → ℂ) (hs : ∀ i, s (b i) = -s i) (i j p q : ι) :
    s p * s q * conj (Matrix.single i j (1 : ℂ) (b p) (b q)) = s i * s j * Matrix.single (b i) (b j) (1 : ℂ) p q := by
  have hi : i = b p ↔ b i = p := by
    constructor
    · intro h
      rw [h, hb]
    · intro h
      rw [← h, hb]
  have hj : j = b q ↔ b j = q := by
    constructor
    · intro h
      rw [h, hb]
    · intro h
      rw [← h, hb]
  by_cases h : b i = p ∧ b j = q
  · obtain ⟨hp, hq⟩ := h
    subst p
    subst q
    simp [Matrix.single_apply, hb, hs]
  · have h' : ¬ (i = b p ∧ j = b q) := by
      rw [hi, hj]
      exact h
    have hr : ¬ (p = b i ∧ q = b j) :=
      fun k => h ⟨k.1.symm, k.2.symm⟩
    have hl : ¬ (b p = i ∧ b q = j) :=
      fun k => h' ⟨k.1.symm, k.2.symm⟩
    simp [Matrix.single_apply, h, h', hr, hl]

theorem signed_unit_adjoint {ι : Type} [DecidableEq ι] (b : Equiv.Perm ι) (s : ι → ℂ)
    (hr : ∀ i, conj (s i) = s i) (i j : ι) :
    (Matrix.single i j (1 : ℂ) - (s i * s j) • Matrix.single (b j) (b i) (1 : ℂ))ᴴ = Matrix.single j i (1 : ℂ) - (s j * s i) • Matrix.single (b i) (b j) (1 : ℂ) := by
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_single, Matrix.conjTranspose_single]
  simp only [star_one, Complex.star_def, map_mul, hr, mul_comm (s i) (s j)]

theorem fixed_imaginary_sum {ι : Type} (r : Matrix ι ι ℂ → Matrix ι ι ℂ)
    (ha : ∀ X Y, r (X + Y) = r X + r Y) (hs : ∀ (c : ℂ) X, r (c • X) = conj c • r X)
    (X Y : Matrix ι ι ℂ) (h : r X = -Y) (k : r Y = -X) :
    r (Complex.I • (X + Y)) = Complex.I • (X + Y) := by
  rw [hs, ha, h, k, Complex.conj_I, ← neg_add, neg_smul, smul_neg, neg_neg, add_comm Y X]

theorem exchanged_sign {ι κ : Type} (e : ι ⊕ ι ≃ κ) (i : κ) :
    Sum.elim (fun _ : ι ↦ (1 : ℂ)) (fun _ : ι ↦ (-1 : ℂ)) (e.symm (e (Sum.swap (e.symm i)))) = -Sum.elim (fun _ : ι ↦ (1 : ℂ)) (fun _ : ι ↦ (-1 : ℂ)) (e.symm i) := by
  rw [Equiv.symm_apply_apply]
  cases e.symm i <;> simp

end BMSZ.Theory.Paper.JAMS.Minimal
