import CombUnipotent.Orbit.Eigenflag.GraphFamily

/-! # Saturation from a uniform scalar torsion bound -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
variable {A D K : Type*} [CommRing A] [CommRing D] [Field K] [Algebra K A] [Algebra K D]
    {ι : Type*} {s : A} {t : D} {n : ℕ} {v : A →ₐ[K] (ι → D)}

/-- The kernel is exactly the saturation of the original equations by the scalar. -/
theorem saturation_kernel [IsDomain D] (hs : ∀ i, v s i = t) (ht : t ≠ 0)
    {J : Ideal A} (hj : J ≤ RingHom.ker v.toRingHom)
    (hb : ∀ x, v x = 0 → s ^ n * x ∈ J) (x : A) :
  x ∈ RingHom.ker v.toRingHom ↔ ∃ m : ℕ, s ^ m * x ∈ J := by
  constructor
  · intro hx
    exact ⟨n, hb x hx⟩
  · rintro ⟨m, hm⟩
    have h : v (s ^ m * x) = 0 := hj hm
    rw [map_mul, map_pow] at h
    change v x = 0
    funext i
    have hi := congrFun h i
    rw [Pi.mul_apply, Pi.pow_apply, hs i] at hi
    exact (mul_eq_zero.mp hi).resolve_left (pow_ne_zero m ht)

end BMSZ.Orbit.Eigenflag
