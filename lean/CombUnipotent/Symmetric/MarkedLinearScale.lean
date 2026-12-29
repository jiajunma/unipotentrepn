import CombUnipotent.Symmetric.MarkedInvolution

/-! # Removing the scalar discrepancy between two semilinear frames -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Frame
open scoped ComplexConjugate

theorem linear_single (r : ℂ) (h : conj r * r = 1) :
    ∃ t : ℂˣ, conj (t : ℂ) * r = (t : ℂ) := by
  by_cases he : r = -1
  · refine ⟨Units.mk0 Complex.I Complex.I_ne_zero, ?_⟩
    change conj Complex.I * r = Complex.I
    simp [he]
  · have hn : r + 1 ≠ 0 := fun hh ↦ he (eq_neg_of_add_eq_zero_left hh)
    refine ⟨Units.mk0 (r + 1) hn, ?_⟩
    change conj (r + 1) * r = r + 1
    rw [map_add, map_one, add_mul, h, one_mul, add_comm]

variable {n : ℕ} (x : Marked n)

theorem linear_scale (r : Fin n → ℂ) (h : ∀ i, conj (r i) * r (x.partner i) = 1) :
    ∃ t : Fin n → ℂˣ, ∀ i, conj (t i : ℂ) * r i = (t (x.partner i) : ℂ) := by
  have hn (i : Fin n) : r i ≠ 0 := by
    intro he
    have hh := h i
    simp [he] at hh
  have hs (i : Fin n) : ∃ z : ℂˣ, x.partner i = i → conj (z : ℂ) * r i = (z : ℂ) := by
    by_cases hi : x.partner i = i
    · obtain ⟨z, hz⟩ := linear_single (r i) (by simpa only [hi] using h i)
      exact ⟨z, fun _ ↦ hz⟩
    · exact ⟨1, fun hh ↦ (hi hh).elim⟩
  choose z hz using hs
  refine ⟨fun i ↦ if x.partner i = i then z i else
    if i < x.partner i then 1 else Units.mk0 (r (x.partner i)) (hn _), ?_⟩
  intro i
  rcases lt_trichotomy i (x.partner i) with hi | hi | hi
  · simp [x.twice i, hi, hi.ne, hi.ne', hi.not_gt]
  · simp only [hi.symm, ite_true]
    exact hz i hi.symm
  · simpa [x.twice i, hi, hi.ne, hi.ne', hi.not_gt] using h (x.partner i)

theorem semilinear_scale (a b : Fin n → ℂˣ)
    (he : ∀ i, conj (b i : ℂ) * (b (x.partner i) : ℂ) =
      conj (a i : ℂ) * (a (x.partner i) : ℂ)) :
    ∃ t : Fin n → ℂˣ, ∀ i, conj (t i : ℂ) * (b i : ℂ) =
      (a i : ℂ) * (t (x.partner i) : ℂ) := by
  let r (i : Fin n) := (b i : ℂ) / (a i : ℂ)
  have hr (i : Fin n) : conj (r i) * r (x.partner i) = 1 := by
    unfold r
    rw [map_div₀, div_mul_div_comm, he, div_self]
    exact mul_ne_zero (by simpa using (a i).ne_zero) (a _).ne_zero
  obtain ⟨t, ht⟩ := linear_scale x r hr
  refine ⟨t, fun i ↦ ?_⟩
  have hh := ht i
  unfold r at hh
  rw [← mul_div_assoc, div_eq_iff (a i).ne_zero, mul_comm _ (a i : ℂ)] at hh
  exact hh

end BMSZ.Counting.Symmetric.Marked.Frame
