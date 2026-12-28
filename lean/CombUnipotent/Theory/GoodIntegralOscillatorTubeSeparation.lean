import CombUnipotent.Theory.GoodIntegralOscillatorCompactCutoff

/-! # Separation of polynomials by nonempty differential tests -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical
namespace OscillatorChoice.Rallis.Fischer

variable {ι : Type} {p : Poly ι}

theorem degree_partial (i : ι) (p : Poly ι) :
    (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  rw [totalDegree]
  apply Finset.sup_le
  intro d hd
  have he := (Skew.detected p d i).mp (mem_support_iff.mp hd)
  have ht := le_totalDegree (mem_support_iff.mpr he)
  simp only [Finsupp.sum_add_index' (h := fun (_ : ι) (n : ℕ) ↦ n) (fun _ ↦ rfl)
      (fun _ _ _ ↦ rfl),
    Finsupp.sum_single_index (h := fun (_ : ι) (n : ℕ) ↦ n) (by rfl)] at ht
  exact Nat.le_sub_one_of_lt ht

theorem constant_of_gradient (hp : ∀ i, pderiv i p = 0) : p = C (p.coeff 0) := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_C]
  by_cases he : m = 0
  · simp [he]
  rw [ite_eq_right he]
  obtain ⟨i,hi⟩ := Finsupp.ne_iff.mp he
  obtain ⟨d,rfl⟩ := Skew.cut hi
  by_contra hn
  have h := (Skew.detected p d i).mpr hn
  simp [hp] at h

/-- A family of polynomials that vanishes at a point and is closed under every
partial derivative consists of zero polynomials. -/
theorem differential_test {T : Poly ι → Prop} (x : ι → ℂ)
    (vanish : ∀ p, T p → eval x p = 0)
    (grad : ∀ p, T p → ∀ i, T (pderiv i p)) (hp : T p) : p = 0 := by
  have hc (q : Poly ι) (hq : T q) (he : q = C (q.coeff 0)) : q = 0 := by
    have h := vanish q hq
    rw [he,eval_C] at h
    rw [he,h,map_zero]
  induction hd : p.totalDegree using Nat.strong_induction_on generalizing p with
  | ind k ih =>
    apply hc p hp
    by_cases hz : k = 0
    · exact totalDegree_eq_zero_iff_eq_C.mp (hd.trans hz)
    apply constant_of_gradient
    intro i
    apply ih _ _ (grad _ hp i) rfl
    have h := degree_partial i p
    omega

end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
