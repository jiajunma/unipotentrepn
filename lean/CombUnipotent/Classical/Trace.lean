import CombUnipotent.Classical.Cartan
import CombUnipotent.Classical.HoweTrace

/-!
# Brackets and the trace pairing in the Cartan decomposition

The sign of the trace form on each real summand follows from positivity of h.
In the complex algebra, the trace orthogonal complement of k inside g is p.
-/

noncomputable section
namespace BMSZ.ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (C : ClassicalSpace V)
variable {A D : Module.End ℂ V}

theorem theta_mul (A D : Module.End ℂ V) :
    C.theta (A * D) = C.theta A * C.theta D := by
  ext x
  simp only [theta_apply, Module.End.mul_apply, C.S_sq]

theorem lie_mem_g (ha : A ∈ C.g) (hd : D ∈ C.g) : ⁅A, D⁆ ∈ C.g := by
  intro x y
  simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, map_sub]
  rw [eq_neg_of_add_eq_zero_left (ha (D x) y), eq_neg_of_add_eq_zero_left (hd (A x) y),
    eq_neg_of_add_eq_zero_left (hd x (A y)), eq_neg_of_add_eq_zero_left (ha x (D y))]
  abel

theorem lie_mem_k (ha : A ∈ C.k) (hd : D ∈ C.k) : ⁅A, D⁆ ∈ C.k := by
  obtain ⟨ha, h⟩ := C.mem_k.mp ha
  obtain ⟨hd, h'⟩ := C.mem_k.mp hd
  exact C.mem_k.mpr ⟨C.lie_mem_g ha hd, by simp only [Ring.lie_def, map_sub, theta_mul, h, h']⟩

theorem lie_k_p (ha : A ∈ C.k) (hd : D ∈ C.p) : ⁅A, D⁆ ∈ C.p := by
  obtain ⟨ha, h⟩ := C.mem_k.mp ha
  obtain ⟨hd, h'⟩ := C.mem_p.mp hd
  refine C.mem_p.mpr ⟨C.lie_mem_g ha hd, ?_⟩
  simp only [Ring.lie_def, map_sub, theta_mul, h, h', mul_neg, neg_mul, neg_sub_neg, neg_sub]

theorem lie_p_p (ha : A ∈ C.p) (hd : D ∈ C.p) : ⁅A, D⁆ ∈ C.k := by
  obtain ⟨ha, h⟩ := C.mem_p.mp ha
  obtain ⟨hd, h'⟩ := C.mem_p.mp hd
  refine C.mem_k.mpr ⟨C.lie_mem_g ha hd, ?_⟩
  simp only [Ring.lie_def, map_sub, theta_mul, h, h', neg_mul_neg]

theorem trace_theta (A : Module.End ℂ V) :
    LinearMap.trace ℂ V (C.theta A) = LinearMap.trace ℂ V A := by
  have hs : C.S * C.S = 1 := by ext x; exact C.S_sq x
  change LinearMap.trace ℂ V (C.S * (A * C.S)) = _
  rw [LinearMap.trace_mul_comm, mul_assoc, hs, mul_one]

theorem trace_k_p (ha : A ∈ C.k) (hd : D ∈ C.p) :
    LinearMap.trace ℂ V (A * D) = 0 := by
  have ht := C.trace_theta (A * D)
  rw [C.theta_mul, (C.mem_k.mp ha).2, (C.mem_p.mp hd).2, mul_neg, map_neg] at ht
  exact neg_eq_self.mp ht

/-- Minus the h-adjoint on g is the composite of the two involutions. -/
theorem adjoint (ha : A ∈ C.g) (x y : V) :
    C.h (C.theta (C.sigma A) x) y = -C.h x (A y) := by
  unfold h
  rw [← C.theta_L, C.theta_sq]
  have h := C.sigma_mem_g ha (C.L x) (C.J y)
  rw [C.sigma_J] at h
  exact eq_neg_of_add_eq_zero_left h

variable [FiniteDimensional ℂ V]

theorem trace_cartan_neg (ha : A ∈ C.g) (hne : A ≠ 0) :
    (LinearMap.trace ℂ V (C.theta (C.sigma A) * A)).re < 0 := by
  obtain ⟨b, hb⟩ := C.exists_trace_basis
  have hn : ∃ i, A (b i) ≠ 0 := by
    by_contra! hz
    exact hne (b.ext fun i ↦ hz i)
  rw [hb, Complex.re_sum]
  simp only [Module.End.mul_apply, C.adjoint ha, Complex.neg_re, Finset.sum_neg_distrib,
    neg_lt_zero]
  apply Finset.sum_pos'
  · intro i _
    by_cases hx : A (b i) = 0
    · simp [hx, h]
    · exact (C.h_pos hx).le
  · obtain ⟨i, hi⟩ := hn
    exact ⟨i, Finset.mem_univ _, C.h_pos hi⟩

theorem trace_compact_neg (ha : A ∈ C.k) (hr : C.IsReal A) (hne : A ≠ 0) :
    (LinearMap.trace ℂ V (A * A)).re < 0 := by
  obtain ⟨hg, hθ⟩ := C.mem_k.mp ha
  simpa only [(C.sigma_eq_iff A).mpr hr, hθ] using C.trace_cartan_neg hg hne

theorem trace_noncompact_pos (ha : A ∈ C.p) (hr : C.IsReal A) (hne : A ≠ 0) :
    0 < (LinearMap.trace ℂ V (A * A)).re := by
  obtain ⟨hg, hθ⟩ := C.mem_p.mp ha
  simpa only [(C.sigma_eq_iff A).mpr hr, hθ, neg_mul, map_neg, Complex.neg_re,
    neg_lt_zero] using C.trace_cartan_neg hg hne

/-- The trace definition of p agrees with the Cartan minus space. -/
theorem mem_p_iff_trace (ha : A ∈ C.g) :
    A ∈ C.p ↔ ∀ D ∈ C.k, LinearMap.trace ℂ V (D * A) = 0 := by
  refine ⟨fun hp _ hd ↦ C.trace_k_p hd hp, fun h ↦ ?_⟩
  have hk := C.compactPart_mem ha
  have hp := C.noncompactPart_mem ha
  suffices C.compactPart A = 0 by
    rw [← C.cartan_sum A, this, zero_add]
    exact hp
  by_contra hn
  obtain ⟨hg, ht⟩ := C.mem_k.mp hk
  have hs : C.theta (C.sigma (C.compactPart A)) = C.sigma (C.compactPart A) := by
    rw [← C.sigma_theta, ht]
  have hneg := C.trace_cartan_neg hg hn
  have hz := h _ (C.mem_k.mpr ⟨C.sigma_mem_g hg, hs⟩)
  have h0 := C.trace_k_p (C.mem_k.mpr ⟨C.sigma_mem_g hg, hs⟩) hp
  have hsum := congrArg (fun X ↦ LinearMap.trace ℂ V (C.sigma (C.compactPart A) * X))
    (C.cartan_sum A)
  simp only [mul_add, map_add, h0, add_zero, hz] at hsum
  rw [hs, hsum, Complex.zero_re] at hneg
  exact lt_irrefl _ hneg

end BMSZ.ClassicalSpace
