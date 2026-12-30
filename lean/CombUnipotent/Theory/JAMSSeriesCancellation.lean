import CombUnipotent.Theory.JAMSCompactSeries

/-! # Cancellation within and across adjacent levels -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Orbit BMSZ.Theory.InducedUnitary
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ.Theory.Paper.JAMS.RankTwo BMSZ.Theory.Paper.JAMS.Minimal
open BMSZ.Theory.Paper.JAMS.PolarPath
open scoped Real ComplexConjugate
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Opposition
open scoped Matrix.Norms.Operator
open BMSZ.Theory.Paper.JAMS.Family
open MeasureTheory Filter Topology

theorem level_adjoints {V : Type} [AddCommGroup V] [Module ℂ V] (B : ℕ → Positive.Form V) {p r : ℕ}
    (E : Fin r → Fin r → Module.End ℂ V) (a : Fin p → Fin r) (h : ∀ k, BlockAdjoints E a (B k)) (n
    : ℕ) :
    BlockAdjoints E a (levelSum B n) := by
  intro i j x y
  simp only [levelSum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ h k i j x y

theorem level_cross_left_sum {V : Type} [AddCommGroup V] [Module ℂ V] (B : ℕ → Positive.Form V) (R
    F : Module.End ℂ V) (h0 : ∀ x y, B 0 (R x) y = 0) (h : ∀ k x y, B (k+1) (R x) y = -B k x (F y))
    (n : ℕ) (x y : V) :
    levelSum B n (R x) y + levelSum B n x (F y) = B n x (F y) := by
  induction n with
  | zero => simp [levelSum, h0]
  | succ n ih =>
    have he : levelSum B (n+1) = levelSum B n + B (n+1) := Finset.sum_range_succ B (n+1)
    rw [he]
    simp only [LinearMap.add_apply, h]
    linear_combination ih

theorem level_cross_right_sum {V : Type} [AddCommGroup V] [Module ℂ V] (B : ℕ → Positive.Form V) (R
    F : Module.End ℂ V) (h0 : ∀ x y, B 0 x (R y) = 0) (h : ∀ k x y, B (k+1) x (R y) = -B k (F x) y)
    (n : ℕ) (x y : V) :
    levelSum B n x (R y) + levelSum B n (F x) y = B n (F x) y := by
  induction n with
  | zero => simp [levelSum, h0]
  | succ n ih =>
    have he : levelSum B (n+1) = levelSum B n + B (n+1) := Finset.sum_range_succ B (n+1)
    rw [he]
    simp only [LinearMap.add_apply, h]
    linear_combination ih

theorem level_diagonal_sign {V : Type} [AddCommGroup V] [Module ℂ V] (B : ℕ → Positive.Form V) (n :
    ℕ) (hp : ∀ n x, Positive.Nonnegative (B n x x)) (x : V) :
    Positive.Nonnegative (levelSum B n x x) := by
  simp only [levelSum, LinearMap.sum_apply, Positive.Nonnegative, Complex.re_sum, Complex.im_sum]
  exact ⟨Finset.sum_nonneg fun k _ ↦ (hp k x).1, Finset.sum_eq_zero fun k _ ↦ (hp k x).2⟩

theorem level_form_continuous {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] (B : ℕ
    → Positive.Form V) (hc : ∀ n, Continuous fun z : V × V ↦ B n z.1 z.2) (n : ℕ) :
    Continuous (fun z : V × V ↦ levelSum B n z.1 z.2) := by
  simp only [levelSum, LinearMap.sum_apply]
  exact continuous_finsetSum _ fun k _ ↦ hc k

theorem level_skew_sum {V : Type} [AddCommGroup V] [Module ℂ V] (B : Positive.Form V) {ι : Type}
    [Fintype ι] (E : ι → ι → Module.End ℂ V) (h : ∀ i j x y, B (E i j x) y = B x (E j i y)) (A : ι
    → ι → ℂ) (ha : ∀ i j, conj (A i j) = - A j i) (x y : V) :
    B ((∑ i, ∑ j, A i j • E i j) x) y + B x ((∑ i, ∑ j, A i j • E i j) y) = 0 := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smulₛₗ, map_smul, smul_eq_mul, h, RingHom.id_apply, ha, neg_mul, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  exact neg_add_cancel _

theorem level_slope_add {V : Type} [AddCommGroup V] [Module ℂ V] (B : ℕ → Positive.Form V) (n : ℕ)
    (R F : Module.End ℂ V) (x : V) :
    levelSlope B n (R+F) x = levelSlope B n R x + levelSlope B n F x := by
  simp only [levelSlope, LinearMap.add_apply, map_add, Complex.add_re]
  ring

theorem level_slope_sum {V : Type} [AddCommGroup V] [Module ℂ V] (B : ℕ → Positive.Form V) (n : ℕ)
    {ι : Type} [Fintype ι] (H : ι → Module.End ℂ V) (x : V) :
    levelSlope B n (∑ i, H i) x = ∑ i, levelSlope B n (H i) x := by
  simp only [levelSlope, LinearMap.sum_apply, map_sum, Complex.add_re, Complex.re_sum, Finset.sum_add_distrib]

theorem level_zero_left {V : Type} [AddCommGroup V] [Module ℂ V] (B : ℕ → Positive.Form V) (hp : ∀
    n x, Positive.Nonnegative (B n x x)) (R : Module.End ℂ V) (h : ∀ x y, B 0 x (R y) = 0) (x y :
    V) :
    B 0 (R x) y = 0 := by
  rw [← Positive.hermitian (hp 0) (R x) y, h, map_zero]

theorem level_cross_endpoint {V : Type} [AddCommGroup V] [Module ℂ V] (B : ℕ → Positive.Form V) (n
    : ℕ) (R F : Module.End ℂ V) (h : ∀ x y, levelSum B n (R x) y + levelSum B n x (F y) = B n x (F
    y)) (k : ∀ x y, levelSum B n x (R y) + levelSum B n (F x) y = B n (F x) y) (c : ℂ) (x : V) :
    levelSlope B n (c • R + conj c • F) x = (conj c * B n x (F x) + c * B n (F x) x).re := by
  unfold levelSlope
  congr 1
  simp only [LinearMap.smul_apply, LinearMap.add_apply, map_add, map_smul,
    map_smulₛₗ, smul_eq_mul, starRingEnd_apply, star_star]
  linear_combination (star c) * h x x + c * k x x

end BMSZ.Theory.Paper.JAMS
