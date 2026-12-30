import CombUnipotent.Theory.JAMSMassLine

/-! # Integral arithmetic for the truncated recurrence -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Orbit BMSZ.Theory.InducedUnitary
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Minimal BMSZ.Theory.Paper.JAMS.RankTwo
open MeasureTheory Filter Topology
open scoped ComplexConjugate
open BMSZ.Theory.Paper.JAMS.Highest

theorem mass_bound_left {G : Type} [MeasurableSpace G] (μ : Measure G) (s a b : G → ℝ) (M N : ℝ)
    (ha : Integrable (fun g ↦ s g^2*a g) μ) (hb : Integrable (fun g ↦ s g^2*b g) μ) :
    (∫ g, s g ^2 * (M*a g-N*b g) ∂μ) = M*(∫ g, s g^2*a g ∂μ)-N*(∫ g, s g^2*b g ∂μ) := by
  have ht : (fun g ↦ s g ^ 2 * (M * a g - N * b g)) =
      fun g ↦ M * (s g ^ 2 * a g) - N * (s g ^ 2 * b g) := by
    funext g
    ring
  rw [ht, integral_sub (ha.const_mul M) (hb.const_mul N), integral_const_mul,
    integral_const_mul]

theorem mass_collect_terms {D R x d L I J A : ℝ} (hr : 0 ≤ R) (ha : A ≤ I) (h : D*J-R*A ≤
    d*(4*L^2*x^2*I)) :
    D*J ≤ (R+(4*d*L^2)*x^2)*I := by
  linarith only [h, mul_le_mul_of_nonneg_left ha hr]

theorem mass_combine_derivatives {X C A B U V J I : ℝ} (hx : 0 ≤ X) (hA : |A| ≤ 2*C*U) (hB : |B| ≤
    2*C*V) (h : 2*C*X*(U+V) ≤ 4*C^2*X^2*I + J) :
    X*(A+B)-J ≤ 4*C^2*X^2*I := by
  have a := mul_le_mul_of_nonneg_left ((le_abs_self A).trans hA) hx
  have b := mul_le_mul_of_nonneg_left ((le_abs_self B).trans hB) hx
  linarith only [h, a, b]

theorem mass_integrate_young {G : Type} [MeasurableSpace G] (μ : Measure G) (u v a b : G → ℝ) (X C
    : ℝ) (hu : Integrable u μ) (hv : Integrable v μ) (ha : Integrable a μ) (hb : Integrable b μ) (h
    : ∀ g, 2*C*X*(u g+v g) ≤ 4*C^2*X^2*a g + b g) :
    2*C*X*((∫ g, u g ∂μ)+(∫ g, v g ∂μ)) ≤ 4*C^2*X^2*(∫ g, a g ∂μ)+(∫ g, b g ∂μ) := by
  have h1 : Integrable (fun g ↦ 2*C*X*(u g+v g)) μ := (hu.add hv).const_mul _
  have h2 : Integrable (fun g ↦ 4*C^2*X^2*a g + b g) μ := (ha.const_mul _).add hb
  have he := integral_mono h1 h2 h
  rw [integral_const_mul, integral_add hu hv, integral_add (ha.const_mul _) hb,
    integral_const_mul] at he
  exact he

theorem mass_reduce_cutoff (p q k : ℕ) (L : ℝ) (hL : 0 ≤ L) (d : ℕ) (hd : (1+2*(2 * ((max p q :
    ℕ):ℝ) + ((max p q : ℕ):ℝ)^2)+L) ≤ (d:ℝ)) {I J : ℝ} (hi : 0 ≤ I) (hb :
    (2*((k:ℝ)+1)-1)*ladderFactor p q (k+1) * J ≤ (2*((k:ℝ)+1)*((ladderWeight p q k + (p:ℝ)/2) *
    (ladderWeight p q k + (q:ℝ)/2)) + L*((k:ℝ)+1)^2) * I) :
    J ≤ ((((k:ℝ)+1) + (d:ℝ))*I) / ((k:ℝ)+1) := by
  have h := mass_recurrence_step p q k L hL d hd (mass_reverse_gap p q k) hi hb
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr
  rw [mul_comm]
  exact h

theorem mass_sum_bound {G : Type} [MeasurableSpace G] (μ : Measure G) {p q : ℕ} (s : G → ℝ) (f :
    Fin p → Fin q → G → ℝ) {T : ℝ} (hi : ∀ i j, Integrable (fun g ↦ s g ^2 * f i j g) μ) (hu : ∀ i
    j, (∫ g, s g ^2 * f i j g ∂μ) ≤ T) :
    (∫ g, s g ^2 * (∑ i, ∑ j, f i j g) ∂μ) ≤ ((p:ℝ)*(q:ℝ)) * T := by
  have hs := mass_integral_sum μ (fun i j g ↦ s g ^ 2 * f i j g) hi
  simp_rw [Finset.mul_sum]
  rw [hs]
  calc
    _ ≤ ∑ _i : Fin p, ∑ _j : Fin q, T :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hu i j
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

theorem mass_sum_scalar {p q : ℕ} (X : ℝ) (v z f : Fin p → Fin q → ℝ) (h : ∀ i j, v i j = 2*(z i j
    + f i j)) :
    (∑ i, ∑ j, (X*v i j - z i j)) = (2*X-1)*(∑ i, ∑ j, z i j) + 2*X*(∑ i, ∑ j, f i j) := by
  classical
  calc
    _ = ∑ i, ∑ j, ((2 * X - 1) * z i j + 2 * X * f i j) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [h i j]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

theorem mass_cut_combination {G : Type} [MeasurableSpace G] (μ : Measure G) (A B Z : G → ℝ) (s : G
    → ℝ) (X : ℝ) (ha : Integrable (fun g ↦ s g ^2 * A g) μ) (hb : Integrable (fun g ↦ s g ^2 * B g)
    μ) (hz : Integrable (fun g ↦ s g ^2 * Z g) μ) :
    (∫ g, s g ^2 * (X*(A g+B g)-Z g) ∂μ) = X*((∫ g, s g ^2 * A g ∂μ)+(∫ g, s g ^2 * B g ∂μ)) - ∫
      g, s g ^2 * Z g ∂μ := by
  have ht : (fun g ↦ s g ^ 2 * (X * (A g + B g) - Z g)) =
      fun g ↦ X * (s g ^ 2 * A g + s g ^ 2 * B g) - s g ^ 2 * Z g := by
    funext g
    ring
  have hi : Integrable (fun g ↦ X * (s g ^ 2 * A g + s g ^ 2 * B g)) μ :=
    (ha.add hb).const_mul X
  rw [ht, integral_sub hi hz, integral_const_mul, integral_add ha hb]

theorem mass_reverse_sum {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n → Fin n →
    Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} (hm : Minors (unshift E)) (hab : ∀ i j,
    a i ≠ b j) (ht : blockSum E b = -blockSum E a) {k : ℕ} {B : Positive.Form V} (hw : ∀ x y, B x
    (blockSum E a y) = (ladderWeight p q k : ℂ) * B x y) (x : V) :
    (∑ i : Fin p, ∑ j : Fin q, (B x (E (b j) (a i) (E (a i) (b j) x))).re) = -((ladderWeight p q
      k + (p:ℝ)/2) * (ladderWeight p q k + (q:ℝ)/2)) * (B x x).re := by
  rw [← mass_diagonal_operator_sum (fun i j ↦ E (b j) (a i)) (fun i j ↦ E (a i) (b j)) B x,
    mass_reverse_polynomial hm hab ht]
  apply mass_real_scalar
  have he := mass_reverse_evaluation (k := k) (B := B) ht hw x
  push_cast at he ⊢
  exact he

end BMSZ.Theory.Paper.JAMS
