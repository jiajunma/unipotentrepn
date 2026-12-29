import CombUnipotent.Analysis.NativeRallisDilationSeries

/-! # Rapid decay from a single derivative estimate -/

noncomputable section
namespace BMSZ.Analysis.StarExact.Dilation
open Filter Topology MeasureTheory
open scoped Classical

variable {V : Type*} [NormedAddCommGroup V]

/-- The residual operators are bounded in every order with a common constant.
One more derivative gives a geometric gain at the current scale. -/
structure Estimates (Q : ℕ → V → V) (M : ℕ → V → ℝ → Prop) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  size : ∀ {v a}, M 0 v a → ‖v‖ ≤ a
  bounded : ∀ {m v a} n, M m v a → M m (Q n v) (c*a)
  gain : ∀ {m v a} n, M (m+1) v a → M m (Q n v) ((1/2:ℝ)^n * (c*a))

def rest (Q : ℕ → V → V) (x : V) : ℕ → V
  | 0 => x
  | n+1 => Q n (rest Q x n)

variable {Q : ℕ → V → V} {M : ℕ → V → ℝ → Prop} {c : ℝ} {x : V}
  (h : Estimates Q M c) (hx : ∀ m, ∃ a, M m x a)
include h hx

theorem rescale (k m : ℕ) (r : ℝ) (hr : 0 ≤ r) (hk : r * (1/2:ℝ)^k * c < 1) :
    ∃ a : ℕ → ℝ, (∀ n, M m (rest Q x n) (a n)) ∧
      Summable (fun n ↦ r^n * a n) := by
  induction k generalizing m r with
  | zero =>
    obtain ⟨b,hb⟩ := hx m
    refine ⟨fun n ↦ c^n*b,?_,?_⟩
    · intro n
      induction n with
      | zero => simpa [rest] using hb
      | succ n ih => simpa only [rest,pow_succ',mul_assoc] using h.bounded n ih
    simp only [pow_zero,mul_one] at hk
    simpa only [mul_pow,mul_assoc] using
      (summable_geometric_of_lt_one (mul_nonneg hr h.nonneg) hk).mul_right b
  | succ k ih =>
    obtain ⟨a,ha,hs⟩ := ih (m+1) (r*(1/2)) (by positivity)
      (by rw [pow_succ',← mul_assoc r] at hk; exact hk)
    obtain ⟨b,hb⟩ := hx m
    refine ⟨fun i ↦ Nat.casesOn (motive := fun _ ↦ ℝ) i b (fun n ↦ (1/2:ℝ)^n * (c*a n)),?_,?_⟩
    · rintro (_ | n)
      · exact hb
      exact h.gain n (ha n)
    rw [← summable_nat_add_iff 1]
    apply (hs.mul_left (r*c)).congr
    intro n
    dsimp
    rw [mul_pow,pow_succ]
    ring

theorem rapid (r : ℝ) (hr : 0 ≤ r) :
    Summable (fun n ↦ r^n * ‖rest Q x n‖) := by
  have ht : Tendsto (fun k : ℕ ↦ r * (1/2:ℝ)^k * c) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul r).mul_const c
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
  obtain ⟨a,ha,hs⟩ := rescale h hx k 0 r hr hk
  exact Summable.of_nonneg_of_le (fun n ↦ by positivity)
    (fun n ↦ mul_le_mul_of_nonneg_left (h.size (ha n)) (by positivity)) hs

end BMSZ.Analysis.StarExact.Dilation
