import CombUnipotent.Analysis.DefiningSpectrumChamber

/-!
# The ordered nonnegative Cartan coordinates are determined by traces
-/

noncomputable section
namespace BMSZ.Analysis.Weights
open Real Finset

variable {m c z : ℕ}

/-- Power sums of squared singular values, with multiplicities. -/
def moments (c z : ℕ) (t : Coord m) (k : ℕ) : ℝ :=
  ∑ i : Axes m c z, (exp (2 * axis t i)) ^ k

section Tests
variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℝ} {b : J → ℝ}

private theorem products (h : ∀ k : ℕ, ∑ i, a i ^ k = ∑ j, b j ^ k)
    (s : Finset ℝ) (k : ℕ) :
    ∑ i, (∏ y ∈ s, (a i - y)) * a i ^ k =
    ∑ j, (∏ y ∈ s, (b j - y)) * b j ^ k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simp [h]
  | @insert x s hx ih =>
    have he (u : ℝ) : (∏ y ∈ insert x s, (u-y)) * u ^ k =
        (∏ y ∈ s, (u-y)) * u ^ (k+1) - x * ((∏ y ∈ s, (u-y)) * u ^ k) := by
      rw [prod_insert hx, pow_succ]
      ring
    simp only [he, sum_sub_distrib, ← mul_sum, ih]

/-- Finite polynomial tests suffice to identify all weighted sums.
The separating polynomials are constructed by deleting one root at a time. -/
theorem tests (h : ∀ k : ℕ, ∑ i, a i ^ k = ∑ j, b j ^ k)
    (f : ℝ → ℝ) : ∑ i, f (a i) = ∑ j, f (b j) := by
  classical
  let S := univ.image a ∪ univ.image b
  have ha (i) : a i ∈ S := mem_union_left _ (mem_image_of_mem a (mem_univ i))
  have hb (j) : b j ∈ S := mem_union_right _ (mem_image_of_mem b (mem_univ j))
  have he (x : ℝ) : (∑ i, if x = a i then f x else 0) =
      ∑ j, if x = b j then f x else 0 := by
    let p (u : ℝ) := ∏ y ∈ S.erase x, (u-y)
    have hp (u : ℝ) (hu : u ∈ S) : (if x = u then f x else 0) = (f x / p x) * p u := by
      by_cases hx : x = u
      · subst u
        have hn : p x ≠ 0 :=
          prod_ne_zero_iff.mpr fun y hy ↦ sub_ne_zero.mpr (mem_erase.mp hy).1.symm
        simp [div_mul_cancel₀ _ hn]
      · have hz : p u = 0 :=
          prod_eq_zero (mem_erase.mpr ⟨Ne.symm hx,hu⟩) (sub_self u)
        simp [hx,hz]
    have h₀ : ∑ i, p (a i) = ∑ j, p (b j) := by
      simpa only [p,pow_zero,mul_one] using products h (S.erase x) 0
    simp_rw [fun i ↦ hp _ (ha i), fun j ↦ hp _ (hb j), ← mul_sum, h₀]
  have hs := sum_congr (s₁ := S) rfl (fun x _ ↦ he x)
  rw [sum_comm, sum_comm (s := S)] at hs
  simpa only [sum_ite_eq',ha,hb,ite_true,sum_ite_eq] using hs

end Tests

theorem moments_fiber {t u : Coord m} (hc : 0 < c)
    (hp : ∀ i, 0 ≤ t i) (hq : ∀ i, 0 ≤ u i) (he : moments c z t = moments c z u) (x : ℝ) :
    Fintype.card {i // t i = x} = Fintype.card {i // u i = x} := by
  classical
  let f (r : ℝ) := if |log r| / 2 = x then (1:ℝ) else 0
  have hw (v : Coord m) (hv : ∀ i, 0 ≤ v i) :
      ∑ i : Axes m c z, f (exp (2 * axis v i)) =
        c * ((Fintype.card {i // v i = x} : ℝ) + Fintype.card {i // v i = x}) + z * f 1 := by
    rw [sum_axes c z v (fun y ↦ f (exp (2*y)))]
    have h₀ (i) : |2 * v i| / 2 = v i := by
      rw [abs_of_nonneg (mul_nonneg (by norm_num) (hv i))]
      ring
    simp only [f, log_exp, mul_neg, abs_neg, h₀, sum_add_distrib, mul_zero, exp_zero,
      sum_boole, Fintype.card_subtype, log_one]
  have h := tests (a := fun i : Axes m c z ↦ exp (2 * axis t i))
    (b := fun i : Axes m c z ↦ exp (2 * axis u i)) (fun k ↦ congrFun he k) f
  rw [hw t hp, hw u hq] at h
  have h' := mul_left_cancel₀ (by positivity : (c:ℝ) ≠ 0) (add_right_cancel h)
  exact_mod_cast (show (Fintype.card {i // t i = x} : ℝ) = Fintype.card {i // u i = x} by
    linarith)

theorem moments_injective {t u : Coord m} (hc : 0 < c)
    (ht : Antitone t) (hu : Antitone u) (hp : ∀ i, 0 ≤ t i) (hq : ∀ i, 0 ≤ u i)
    (he : moments c z t = moments c z u) : t = u := by
  let e (x) := Fintype.equivOfCardEq (moments_fiber hc hp hq he x)
  have h : u ∘ Equiv.ofFiberEquiv e = t := funext (Equiv.ofFiberEquiv_map e)
  rw [← h] at ht ⊢
  exact Tuple.unique_antitone ht (show Antitone (u ∘ Equiv.refl _) from hu)

end BMSZ.Analysis.Weights
