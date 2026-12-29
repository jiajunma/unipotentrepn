import CombUnipotent.Orbit.Eigenflag.ConeVertex

/-! # The radical of the ideal of denominators -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open MvPolynomial

variable {R A : Type} [CommRing R] [CommRing A]
  {f : R →+* A} {r s : R} {a b : A}

/-- Base elements that bring a given target element into the image.
There is no injectivity hypothesis. -/
def clearing_ideal (f : R →+* A) (a : A) : Ideal R where
  carrier := {r | ∃ t, f t = f r * a}
  zero_mem' := ⟨0,by rw [map_zero,zero_mul]⟩
  add_mem' := by
    rintro x y ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u+v,by rw [map_add,map_add,hu,hv,add_mul]⟩
  smul_mem' := by
    rintro x y ⟨u,hu⟩
    exact ⟨x*u,by rw [smul_eq_mul,map_mul,map_mul,hu,mul_assoc]⟩

theorem mem_clearing_ideal : r ∈ clearing_ideal f a ↔ ∃ t, f t = f r * a := Iff.rfl

theorem ker_le_clearing (f : R →+* A) (a : A) :
    RingHom.ker f ≤ clearing_ideal f a := by
  intro r hr
  exact ⟨0,by rw [map_zero,RingHom.mem_ker.mp hr,zero_mul]⟩

/-- It suffices to find a denominator locally at every geometric
point of the ambient principal open. -/
theorem clear_by_power (k : Type) [Field k] [IsAlgClosed k]
    [Algebra k R] [Algebra.FiniteType k R]
    (h : ∀ x : R →ₐ[k] k, x s ≠ 0 → ∃ r ∈ clearing_ideal f a, x r ≠ 0) :
    ∃ t n, f t = f s ^ n * a := by
  have hs : Ideal.span {s} ≤ (clearing_ideal f a).radical := by
    apply radical_of_points k
    intro x hx
    apply Ideal.span_le.mpr
    rintro _ (rfl : _ = s)
    by_contra hn
    obtain ⟨r,hr,he⟩ := h x hn
    exact he (hx hr)
  obtain ⟨n,hn⟩ := hs (Ideal.subset_span (Set.mem_singleton s))
  obtain ⟨t,ht⟩ := mem_clearing_ideal.mp hn
  exact ⟨t,n,by rw [ht,map_pow]⟩

end BMSZ.Orbit.Eigenflag
