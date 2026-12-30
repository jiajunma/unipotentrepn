import CombUnipotent.Theory.JAMSReflectedCalculations

/-! # Real weights and nonnegative differences from the normalized root strings -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ.Theory.Paper.JAMS.Highest

theorem reflected_highest_scalar {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {X :
    Fin n → Fin n → Module.End ℂ V} (hr : ReflectedRelations f X) {μ : Fin n → ℂ} {v : V} (hw :
    TopWeight X μ v) :
    (∑ i, ∑ j, X i j (X j i v)) = ((∑ i, μ i ^ 2) + ∑ i, ∑ j, if i < j then oppositeFactor f i j
      * (μ i - μ j) else 0) • v := by
  let x := fun i j ↦ X i j (X j i v)
  have hd : ∀ i, x i i = μ i ^ 2 • v := fun i ↦ diagonal_square (X i i) v _ (hw.2.1 i)
  have hpair : ∀ i j, i < j → x i j + x j i = (oppositeFactor f i j * (μ i - μ j)) • v := fun i j h ↦ reflected_pair_action hr hw h
  change (∑ i, ∑ j, x i j) = _
  rw [upper_triangle_sum x, weight_diagonal_sum μ x v hd, reflected_pair_sum (f := f) μ x v hpair, add_smul]

theorem reflected_pairs_nonnegative {f : Family} {n : ℕ} (μ : Fin n → ℂ) (hd : ∀ i j, i < j →
    oppositeFactor f i j ≠ 0 → (μ i - μ j).im = 0 ∧ 0 ≤ (μ i - μ j).re) :
    0 ≤ (∑ i, ∑ j, if i < j then oppositeFactor f i j * (μ i - μ j) else 0).re := by
  rw [Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [Complex.re_sum]
  apply Finset.sum_nonneg
  intro j _
  by_cases hij : i < j
  · rw [if_pos hij]
    rcases opposite_factor_values f i j with h | h | h
    · rw [h, one_mul]
      exact (hd i j hij (by rw [h]; norm_num)).2
    · rw [h, zero_mul, Complex.zero_re]
    · rw [h, two_mul, Complex.add_re]
      have hu := (hd i j hij (by rw [h]; norm_num)).2
      exact add_nonneg hu hu
  · rw [if_neg hij, Complex.zero_re]

theorem reflected_slot_growth {n : ℕ} {i j : Fin n} (hij : i < j) :
    0 < (-(i.val : ℝ) + (i.rev.val : ℝ)) - (-(j.val : ℝ) + (j.rev.val : ℝ)) := by
  have h1 : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
  have h2 : (j.rev.val : ℝ) < (i.rev.val : ℝ) :=
    Nat.cast_lt.mpr (show j.rev.val < i.rev.val from Fin.rev_lt_rev.mpr hij)
  linarith

theorem reflected_string_bound {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {X :
    Fin n → Fin n → Module.End ℂ V} [FiniteDimensional ℂ V] (hr : ReflectedRelations f X) {μ : Fin
    n → ℂ} {v : V} (hw : TopWeight X μ v) {i j : Fin n} (hij : i < j) (ha : oppositeFactor f i j ≠
    0) :
    (μ i - μ j).im = 0 ∧ 0 ≤ (μ i - μ j).re := by
  obtain ⟨m, hm, he⟩ := projected_coroot_positive hij.ne
  let r : ℂ := 2 / (m : ℂ)
  let t : ℂ := r / oppositeFactor f i j
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hrm : r * projectedIncrement i j = 2 := by
    rw [he]
    exact div_mul_cancel₀ _ hm0
  have ht : t * oppositeFactor f i j = r := by
    exact div_mul_cancel₀ _ ha
  have hH : (r • (X i i - X j j)) v = (r * (μ i - μ j)) • v := by
    rw [LinearMap.smul_apply]
    rw [diagonal_difference _ _ v _ _ (hw.2.1 i) (hw.2.1 j), smul_smul]
  obtain ⟨k, hk⟩ := primitive_difference (r • (X i i - X j j)) (X i j)
    (t • X j i) v (r * (μ i - μ j)) hw.1 hH (hw.2.2 i j hij)
    (normalized_opposite (X i i - X j j) (X i j) (X j i) r t
      (oppositeFactor f i j) ht (hr.2.1 i j))
    (normalized_upper (X i i - X j j) (X i j) r (projectedIncrement i j) hrm
      (reflected_coroot hr i j))
    (normalized_lower (X i i - X j j) (X j i) r t (projectedIncrement i j) hrm
      (reflected_lower_coroot hr i j))
  exact normalized_weight_bound (μ i - μ j) m k hm hk

theorem reflected_subspace_relations {f : Family} {n : ℕ} (hc : classicalSize f n) {V : Type}
    [AddCommGroup V] [Module ℂ V] (d : f.U n →ₐ[ℂ] Module.End ℂ V) (S : Submodule ℂ V) (hp : ∀ x :
    f.Lie n, ∀ v ∈ S, d (ι ℂ x) v ∈ S) :
    ReflectedRelations f (fun i j ↦ (d (ι ℂ (projectedUnit hc i j))).restrict (hp (projectedUnit
      hc i j))) := by
  exact reflected_restrict (reflected_generator_relations hc d) S (fun i j ↦ hp (projectedUnit hc i j))

theorem reflected_weight_real {f : Family} {n : ℕ} (hp : f = .orthogonal → n ≠ 2) (μ : Fin n → ℂ)
    (hr : ∀ i, μ i.rev = -μ i) (hd : ∀ i j, i < j → oppositeFactor f i j ≠ 0 → (μ i - μ j).im = 0 ∧
    0 ≤ (μ i - μ j).re) (i : Fin n) :
    (μ i).im = 0 := by
  have hc (a b : Fin n) (ha : oppositeFactor f a b ≠ 0) : (μ a).im = (μ b).im := by
    rcases lt_trichotomy a b with h | h | h
    · exact sub_eq_zero.mp (by rw [← Complex.sub_im]; exact (hd a b h ha).1)
    · rw [h]
    · have hab : oppositeFactor f b a ≠ 0 := by
        rw [opposite_factor_symmetric f a b]
        exact ha
      have hdiff : (μ b).im - (μ a).im = 0 := by
        rw [← Complex.sub_im]
        exact (hd b a h hab).1
      exact (sub_eq_zero.mp hdiff).symm
  have he : (μ i).im = (μ i.rev).im := by
    by_cases hi : i = i.rev
    · exact congrArg (fun k ↦ (μ k).im) hi
    · by_cases hf : f = .orthogonal
      · have hn : 2 < n := by
          have hne := hp hf
          have hv : i.val ≠ i.rev.val := fun h ↦ hi (Fin.ext h)
          have hi_bound : i.val < n := i.isLt
          rw [Fin.val_rev] at hv
          omega
        obtain ⟨k, hki, hkr⟩ := third_fin_index hn i i.rev
        exact (hc i k (by simp [oppositeFactor, hkr])).trans
          (hc i.rev k (by simp [oppositeFactor, hki])).symm
      · apply hc
        simp [oppositeFactor, formSymmetry, hf] <;> norm_num
  rw [hr i, Complex.neg_im] at he
  linarith

theorem restricted_quadratic_scalar {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (X : Fin n →
    Fin n → Module.End ℂ V) (z : ℂ) (hz : ∀ v, (∑ i, ∑ j, X i j (X j i v)) = z • v) (S : Submodule
    ℂ V) (hp : ∀ i j, ∀ v ∈ S, X i j v ∈ S) (w : S) :
    (∑ i, ∑ j, (X i j).restrict (hp i j) ((X j i).restrict (hp j i) w)) = z • w := by
  let Y := fun i j ↦ (X i j).restrict (hp i j)
  apply Subtype.ext
  change S.subtype (∑ i, ∑ j, Y i j (Y j i w)) = z • (w : V)
  simp only [map_sum]
  exact hz w

end BMSZ.Theory.Paper.JAMS.Family
