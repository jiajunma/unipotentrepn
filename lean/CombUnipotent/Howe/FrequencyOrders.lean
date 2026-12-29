import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-!
# Uniform derivative estimates for products of local multipliers

Only the zeroth derivative has to be small on the compact set.
At each order, Leibniz gives a contracting term and a sum of terms
already controlled by induction on the order. All estimates are
uniform over the letters in the word, including repeated letters.
-/

noncomputable section
namespace BMSZ.Howe.Scale.Frequency
open scoped SchwartzMap ContDiff

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ι : Type} [Fintype ι] {s : Set V} {r : ℝ}
  (A : ι → 𝓢(V, ℂ) → 𝓢(V, ℂ)) (ψ : 𝓢(V, ℂ))

def word : List ι → 𝓢(V, ℂ)
  | [] => ψ
  | i :: w => A i (word w)

variable (m : ι → V → ℂ) (ha : ∀ i φ x, A i φ x = m i x * φ x)

include ha in
omit [Fintype ι] in
theorem support (hψ : tsupport ψ ⊆ s) (w : List ι) :
    tsupport (word A ψ w) ⊆ s := by
  induction w with
  | nil => exact hψ
  | cons i w ih =>
    apply Set.Subset.trans _ ih
    apply closure_mono
    intro x hx hz
    apply hx
    rw [word, ha, show word A ψ w x = 0 from hz, mul_zero]

theorem costs (hs : IsCompact s) (hd : ∀ i, ContDiff ℝ ∞ (m i)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ x ∈ s, ‖iteratedFDeriv ℝ k (m i) x‖ ≤ C := by
  have h (i) : ∃ C : ℝ, ∀ x ∈ s, ‖iteratedFDeriv ℝ k (m i) x‖ ≤ C := by
    obtain ⟨C, hC⟩ := (hs.image ((hd i).continuous_iteratedFDeriv
      (by exact_mod_cast le_top : (k : ℕ∞ω) ≤ ∞)).norm).bddAbove
    exact ⟨C, fun x hx ↦ hC ⟨x,hx,rfl⟩⟩
  choose f hf using h
  obtain ⟨C,hC⟩ := (Set.finite_range f).bddAbove
  exact ⟨max C 0, le_max_right _ _, fun i x hx ↦
    (hf i x hx).trans ((hC (Set.mem_range_self i)).trans (le_max_left _ _))⟩

include ha in
theorem derivatives (hψ : tsupport ψ ⊆ s) (hs : IsCompact s) (hr : 0 < r)
    (hd : ∀ i, ContDiff ℝ ∞ (m i)) (hm : ∀ i, ∀ x ∈ s, ‖m i x‖ ≤ r/2) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : List ι) x,
      ‖iteratedFDeriv ℝ d (word A ψ w) x‖ ≤ C * r^w.length := by
  classical
  choose F hf hF using costs m hs hd
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have hl (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ (k < d → ∀ (w : List ι) x,
        ‖iteratedFDeriv ℝ k (word A ψ w) x‖ ≤ C * r^w.length) := by
      by_cases h : k < d
      · obtain ⟨C,hc,hC⟩ := ih k h
        exact ⟨C,hc,fun _ ↦ hC⟩
      exact ⟨0, le_rfl, fun hh ↦ (h hh).elim⟩
    choose B hb hB using hl
    let D : ℝ := ∑ i ∈ Finset.range d,
      (d.choose (i+1) : ℝ) * F (i+1) * B (d-(i+1))
    let C := max (SchwartzMap.seminorm ℂ 0 d ψ) (D/(r/2))
    have hc : 0 ≤ C := (apply_nonneg _ _).trans (le_max_left _ _)
    have he : D ≤ C * (r/2) := (div_le_iff₀ (half_pos hr)).mp (le_max_right _ _)
    refine ⟨C, hc, fun w ↦ ?_⟩
    induction w with
    | nil =>
      intro x
      rw [word, List.length_nil, pow_zero, mul_one]
      exact (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ ψ d x).trans (le_max_left _ _)
    | cons j w hw =>
      intro x
      by_cases hx : x ∈ s
      · have hfun : ⇑(word A ψ (j :: w)) = (fun x ↦ m j x * word A ψ w x) :=
          funext fun x ↦ ha _ _ _
        rw [hfun, List.length_cons, pow_succ]
        apply (norm_iteratedFDeriv_mul_le (hd j) ((word A ψ w).smooth ⊤)
          x (by exact_mod_cast le_top : (d : ℕ∞ω) ≤ ∞)).trans
        rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul,
          norm_iteratedFDeriv_zero, Nat.sub_zero]
        have hk : (∑ i ∈ Finset.range d,
            (d.choose (i+1) : ℝ) * ‖iteratedFDeriv ℝ (i+1) (m j) x‖ *
              ‖iteratedFDeriv ℝ (d-(i+1)) (word A ψ w) x‖) ≤ D * r^w.length := by
          unfold D
          rw [Finset.sum_mul]
          apply Finset.sum_le_sum
          intro i hi
          rw [mul_assoc _ (B _)]
          have hi' := Finset.mem_range.mp hi
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hF _ j x hx) (by positivity))
            (hB _ (by omega) w x) (norm_nonneg _)
            (mul_nonneg (by positivity) (hf _))
        exact (add_le_add (hk.trans (mul_le_mul_of_nonneg_right he (by positivity)))
          (mul_le_mul (hm _ x hx) (hw x) (norm_nonneg _) (half_pos hr).le)).trans_eq (by ring)
      have hz : iteratedFDeriv ℝ d (word A ψ (j :: w)) x = 0 := by
        by_contra h
        exact hx (support A ψ m ha hψ _ (support_iteratedFDeriv_subset d h))
      rw [hz, norm_zero]
      positivity

end BMSZ.Howe.Scale.Frequency
