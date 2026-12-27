import CombUnipotent.Cartans.RealMatrixPacketSignedFixed

/-! # Recovering lower strata from regular character restrictions -/

noncomputable section

namespace BMSZ.Counting.Cartans.OrbitTable
open Module Representation
open scoped Classical ComplexConjugate Real

variable {I V U : Type} [Finite I] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup U] [Module ℂ U]

/-- Test a vector on every Cartan stratum at or above the given height. -/
theorem below_from_restrictions (b : Basis I ℂ V) (r : I → ℕ)
    (observe : ℕ → V →ₗ[ℂ] U) (v : I → U) (hv : LinearIndependent ℂ v)
    (low : ∀ i n, r i < n → observe n (b i) = 0)
    (same : ∀ i, observe (r i) (b i) = v i)
    (x : V) (d : ℕ) (hx : ∀ n, d ≤ n → observe n x = 0) :
    x ∈ Submodule.span ℂ (b '' {i | r i < d}) := by
  let _ := Fintype.ofFinite I
  rw [b.mem_span_image]
  intro i hi
  change r i < d
  by_contra! hn
  obtain ⟨j,hj,hm⟩ := Finset.exists_max_image (b.repr x).support r ⟨i,hi⟩
  let a (k : I) := if r k = r j then b.repr x k else 0
  have hz : ∑ k, a k • v k = 0 := by
    have h := hx (r j) (hn.trans (hm i hi))
    conv_lhs at h => rw [← b.sum_repr x]
    rw [map_sum] at h
    refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) h
    rw [map_smul]
    by_cases he : r k = r j
    · rw [show a k = b.repr x k by simp [a,he],← he,same]
    rw [show a k = 0 by simp [a,he],zero_smul]
    by_cases hk : k ∈ (b.repr x).support
    · rw [low _ _ (lt_of_le_of_ne (hm k hk) he),smul_zero]
    · rw [not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hk),zero_smul]
  have he := Fintype.linearIndependent_iff.mp hv a hz j
  exact (Finsupp.mem_support_iff.mp hj) (by simpa [a] using he)

/-- Alternants supported on disjoint lists of independent characters
are independent when each list carries a distinguished nonzero term. -/
theorem independent_sums {N : I → Type} [∀ i, Fintype (N i)]
    (atom : (Σ i, N i) → U) (h : LinearIndependent ℂ atom)
    (sign : ∀ i, N i → ℂ) (nz : ∀ i, ∃ u, sign i u ≠ 0) :
    LinearIndependent ℂ (fun i ↦ ∑ u, sign i u • atom ⟨i,u⟩) := by
  let _ := Fintype.ofFinite I
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  let f (k : Σ i, N i) := a k.1 * sign k.1 k.2
  have hf : ∑ k, f k • atom k = 0 := by
    rw [Fintype.sum_sigma]
    simpa only [f,Finset.smul_sum,smul_smul] using ha
  obtain ⟨u,hu⟩ := nz i
  exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp h f hf ⟨i,u⟩)).resolve_right hu

end BMSZ.Counting.Cartans.OrbitTable
