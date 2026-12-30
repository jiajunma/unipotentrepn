import CombUnipotent.Orbit.Eigenflag.GraphFamily

/-! # The denominator bound after removing the kernel -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
variable {A D K : Type*} [CommRing A] [CommRing D] [Field K] [Algebra K A] [Algebra K D]
    {ι : Type*} {s : A} {t : D} {n : ℕ} {v : A →ₐ[K] (ι → D)}

/-- Passing to the image preserves the same denominator bound. -/
theorem projected_power_bound (hv : power_bound v.toRingHom s n) :
  power_bound (Ideal.kerLiftAlg v).toRingHom (Ideal.Quotient.mk (RingHom.ker v.toRingHom) s) n := by
  intro b
  obtain ⟨a, ha⟩ := hv b
  exact ⟨Ideal.Quotient.mk (RingHom.ker v.toRingHom) a, ha⟩

end BMSZ.Orbit.Eigenflag
