import CombUnipotent.Annihilator.GeneratorBasis
import CombUnipotent.Annihilator.FiniteWords
import CombUnipotent.Annihilator.VermaProper
import CombUnipotent.Annihilator.DominantModules
import CombUnipotent.Annihilator.PositiveHeight

/-! # The highest basis vector and a finite-dimensionality test

Keep the original cyclic vector when extracting a basis. In any
dimension, a lower bound along a positive direction makes all
sufficiently long lowering words vanish.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Flag.Roots

open Module Wall BMSZ.Theory
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem finite_basis_of_lowered (h : R.Lowered) {δ : B.Weight}
    {M : Fibre D.U} (hq : R.IsSimpleQuotient (δ + R.rho) M)
    [FiniteDimensional ℂ M.V] :
    ∃ (n : ℕ) (e : Basis (Fin n) ℂ M.V) (w : Fin n → B.Weight) (j : Fin n),
      w j = δ ∧
      (∀ i, i ≠ j → ∃ l : List R.positive, l ≠ [] ∧ w i + (l.map Subtype.val).sum = δ) ∧
      ∀ (H : B.h) (i : Fin n), M.d (D.gen H.val) (e i) = w i H • e i := by
  obtain ⟨_, v, hv, hr, hc⟩ := hq
  let x := fun l : List R.positive ↦ M.d (word R.lower l) v
  have hx : x [] ≠ 0 := by simpa [x, word] using hv
  obtain ⟨n, b, p, j, hp, hj, hb⟩ := basis_with_generator x [] hx (h _ M v ⟨hr, hc⟩)
  refine ⟨n, b, fun i ↦ δ - ((p i).map Subtype.val).sum, j, ?_, ?_, ?_⟩
  · simp [hj]
  · intro i hi
    exact ⟨p i, fun e ↦ hi (hp (e.trans hj.symm)), sub_add_cancel _ _⟩
  · intro H i
    rw [hb]
    exact (B.at_iff _ _ _).mp (R.shifted_word hr (p i)) H

theorem word_length_le {H : B.h} (hH : ∀ a : R.positive, 1 ≤ (a.val H).re)
    (l : List R.positive) : (l.length : ℝ) ≤ ((l.map Subtype.val).sum H).re := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Nat.cast_succ, List.map_cons, List.sum_cons,
      LinearMap.add_apply, Complex.add_re, add_comm (l.length : ℝ)]
    exact add_le_add (hH a) ih

theorem finite_of_lower_bound (h : R.Lowered) {δ : B.Weight}
    {M : Fibre D.U} (hq : R.IsSimpleQuotient (δ + R.rho) M)
    {H : B.h} (hH : ∀ a : R.positive, 1 ≤ (a.val H).re)
    (c : ℝ) (bound : ∀ μ : B.Weight, ∀ x ∈ B.spaceAt M μ, x ≠ 0 → c ≤ (μ H).re) :
    FiniteDimensional ℂ M.V := by
  obtain ⟨_, v, _, hr, hc⟩ := hq
  obtain ⟨N, hN⟩ := exists_nat_gt ((δ H).re - c)
  refine finite_of_bounded_words _ (h _ M v ⟨hr, hc⟩) N ?_
  intro l hl
  by_contra hn
  have hb := bound _ _ (R.shifted_word hr l) hn
  rw [LinearMap.sub_apply, Complex.sub_re] at hb
  have hi : (N : ℝ) < l.length := by exact_mod_cast hl
  linarith [R.word_length_le hH l]

end BMSZ.Counting.Continuation.AV.Flag.Roots
