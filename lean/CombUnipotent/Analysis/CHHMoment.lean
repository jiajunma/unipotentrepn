import CombUnipotent.Analysis.CHHSum
import CombUnipotent.Analysis.CHHSequence

/-!
# The Hermitian moment argument in the CHH proof

The weak recursion determines the mixed moments by moving one step from
the first slot to the second. A positive test value would yield a
strictly larger Rayleigh quotient than the regular upper bound.
-/

noncomputable section
namespace BMSZ.Analysis.Positive.CHH
open scoped InnerProductSpace ComplexConjugate

variable {G Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] {r : ℕ}

namespace Moment

theorem self (v : Fin r → Q) :
    (dot v v).re = ∑ i, ‖v i‖ ^ 2 := by
  have h : dot v v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    rw [dot,Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
      rfl
  rw [h,Complex.ofReal_re]

theorem swap (v w : Fin r → Q) : star (dot v w) = dot w v := by
  simp only [dot,star_sum,Complex.star_def,inner_conj_symm]

theorem cauchy (v w : Fin r → Q) :
    (dot v w).re ^ 2 ≤ (dot v v).re * (dot w w).re := by
  rw [self,self]
  refine le_trans (sq_le_sq.mpr ?_) (Finset.sum_mul_sq_le_sq_mul_sq
    Finset.univ (fun i ↦ ‖v i‖) (fun i ↦ ‖w i‖))
  refine (Complex.abs_re_le_norm _).trans ?_
  refine (norm_sum_le _ _).trans ?_
  exact (Finset.sum_le_sum fun i _ ↦ norm_inner_le_norm _ _).trans (le_abs_self _)

end Moment

variable [Group G] [TopologicalSpace G] {D : Set G} [CompactSpace D]
  {τ : Action G Q}

theorem Moment.even (L : DualTest D r) (hs : Hermitian L)
    (hτ : ∀ z, Continuous fun g ↦ τ g z) (u : ℕ → Fin r → Q) {e : ℝ}
    (hop : ∀ n w, dot w (u (n+1)) =
      L (matrix D τ hτ w (u n)) + (e : ℂ) * dot w (u n)) (n : ℕ) :
    dot (u 0) (u (2*n)) = dot (u n) (u n) := by
  have hs' (v w : Fin r → Q) :
      star (L (matrix D τ hτ w v)) = L (matrix D τ hτ v w) := by
    symm
    apply hs
    intro i j g k hk
    change coeff τ (v i) (w j) g = star (coeff τ (w j) (v i) k)
    rw [← hk, coeff_star τ]
  have move (k m : ℕ) : dot (u (k+1)) (u m) = dot (u k) (u (m+1)) := by
    rw [← Moment.swap (u m) (u (k+1)),hop,hop,star_add,hs',star_mul,Moment.swap]
    simp [mul_comm]
  have step (k m : ℕ) : dot (u k) (u m) = dot (u 0) (u (m+k)) := by
    induction k generalizing m with
    | zero => rfl
    | succ k ih => rw [move,ih,Nat.add_assoc,Nat.add_comm 1]
  simpa only [two_mul] using (step n n).symm

theorem moment (L : DualTest D r) (hs : Hermitian L)
    (hτ : ∀ z, Continuous fun g ↦ τ g z) (u : ℕ → Fin r → Q) {e A B : ℝ}
    (he : 0 < e) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hop : ∀ n w, dot w (u (n+1)) =
      L (matrix D τ hτ w (u n)) + (e : ℂ) * dot w (u n))
    (hb : ∀ p : ℝ, 2 < p → ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      ‖dot (u 0) (u n)‖ ≤ C * e^n * (A * B^n)^(1/2 - 1/p)) :
    (L (matrix D τ hτ (u 0) (u 0))).re ≤ 0 := by
  let f := fun n ↦ (dot (u 0) (u n)).re
  have h0 : 0 ≤ f 0 := by
    unfold f
    rw [Moment.self]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq (n : ℕ) : f n ^ 2 ≤ f 0 * f (2*n) := by
    unfold f
    rw [Moment.even L hs hτ u hop]
    exact Moment.cauchy _ _
  by_contra! h
  have h1 : e * f 0 < f 1 := by
    unfold f
    rw [hop 0,Complex.add_re,Complex.re_ofReal_mul]
    exact lt_add_of_pos_left _ h
  have h1' : 0 < f 1 := lt_of_le_of_lt (mul_nonneg he.le h0) h1
  have h0' : 0 < f 0 := by
    refine h0.lt_of_ne ?_
    intro hz
    have h2 := hsq 1
    rw [← hz,zero_mul] at h2
    exact (sq_pos_of_pos h1').not_ge h2
  have ht : 0 < f 1 / f 0 := div_pos h1' h0'
  apply ((lt_div_iff₀ h0').mpr h1).not_ge
  refine chh_sequence ht hA hB he.le h0' (div_mul_cancel₀ _ h0'.ne').le hsq ?_
  intro p hp
  obtain ⟨C,hC,hp'⟩ := hb p hp
  exact ⟨C,hC,fun n ↦ (Complex.abs_re_le_norm _).trans (hp' n)⟩

end BMSZ.Analysis.Positive.CHH
