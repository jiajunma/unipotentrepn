import CombUnipotent.Howe.Quadratic

/-!
# Polarization of powers and the graded algebra of invariants

Interpolation over the infinite field of complex numbers extracts
coefficients with values in an arbitrary vector space. In particular
the product of two homogeneous components lies in the component of
the sum of the degrees. This gives the reverse inclusion for the
quadratic generation theorem.
-/

noncomputable section
namespace BMSZ.Howe.Fischer
open Module Polynomial

theorem extract {W : Type*} [AddCommGroup W] [Module ℂ W] {S : Submodule ℂ W}
    (c : ℕ → W) {m d : ℕ} (hm : m ≤ d)
    (h : ∀ t : ℂ, ∑ i ∈ Finset.range (d+1), t ^ i • c i ∈ S) : c m ∈ S := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp fun L hL ↦ ?_
  let p : ℂ[X] := ∑ i ∈ Finset.range (d+1), C (L (c i)) * X ^ i
  have hp : p = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    suffices ∀ t, p.eval t = (0 : ℂ[X]).eval t by
      simpa [this] using (Set.infinite_univ : (Set.univ : Set ℂ).Infinite)
    intro t
    have hz := (Submodule.mem_dualAnnihilator _).mp hL _ (h t)
    rw [eval_zero]
    simp only [p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using hz
  have hc := congrArg (fun f : ℂ[X] ↦ f.coeff m) hp
  simpa [p, finsetSum_coeff, coeff_C_mul_X_pow, Nat.lt_succ_of_le hm] using hc

theorem extract_product {V : Type*} (f g : V → ℂ) {i j : ℕ}
    {S : Submodule ℂ (V → ℂ)}
    (h : ∀ t : ℂ, (t • f + g) ^ (i+j) ∈ S) : f ^ i * g ^ j ∈ S := by
  let d := i+j
  let c (k : ℕ) := (d.choose k : ℂ) • (f ^ k * g ^ (d-k))
  have hm : i ≤ d := Nat.le_add_right _ _
  have e (t : ℂ) : (∑ k ∈ Finset.range (d+1), t ^ k • c k) = (t • f + g) ^ d := by
    funext v
    simp only [Finset.sum_apply, c, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply,
      Pi.add_apply, smul_eq_mul, add_pow]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow]; ring
  have hc := extract c hm (S := S) (fun t ↦ (e t).symm ▸ h t)
  have hn : (d.choose i : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm).ne'
  have ha : f ^ i * g ^ (d-i) ∈ S := (S.smul_mem_iff hn).mp hc
  simpa [d] using ha

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {i j : ℕ} {G : Set (End ℂ E)}

theorem dual_product (L M : Dual ℂ E) :
    (⇑L ^ i * ⇑M ^ j) ∈ space E (i+j) := by
  refine extract_product _ _ fun t ↦ ?_
  exact dual_power (t • L + M)

theorem multiply : space E i * space E j ≤ space E (i+j) := by
  refine Submodule.mul_le.mpr ?_
  intro f hf g hg
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨v, rfl⟩ := h
    induction hg using Submodule.span_induction with
    | mem g h =>
      obtain ⟨w, rfl⟩ := h
      exact dual_product (InnerProductSpace.toDualMap ℂ E v).toLinearMap
        (InnerProductSpace.toDualMap ℂ E w).toLinearMap
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul c _ _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c _ _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

theorem multiply_fixed : fixed G i * fixed G j ≤ fixed G (i+j) := by
  refine Submodule.mul_le.mpr fun f hf g hg ↦ ⟨multiply (Submodule.mul_mem_mul hf.1 hg.1), ?_⟩
  intro u hu z
  simp only [Pi.mul_apply, hf.2 u hu, hg.2 u hu]

theorem fixed_pow (n : ℕ) : (fixed G 2) ^ n ≤ fixed G (2*n) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.mul_zero, Submodule.one_le]
    refine ⟨?_, fun _ _ _ ↦ rfl⟩
    have h : power 0 (0 : E) = 1 := funext fun _ ↦ pow_zero _
    rw [← h]
    exact power_mem _
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    exact (mul_le_mul_left ih _).trans multiply_fixed

theorem quadratic_exact {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] (X : A →ₗ[ℝ] End ℂ E)
    (rot : Rotations X G) (pol : Dense (polarLocus X G)) {u : A} (unit : X u = 1) (n : ℕ) :
    fixed G (2*n) = (fixed G 2) ^ n := by
  refine le_antisymm ((quadratic_generation X rot pol unit n).trans ?_) (fixed_pow n)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨q, rfl⟩
  exact Submodule.pow_mem_pow _ q.prop n

end BMSZ.Howe.Fischer
