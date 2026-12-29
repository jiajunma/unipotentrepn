import CombUnipotent.Orbit.Eigenflag.LatticeLength
import CombUnipotent.AC.OrbitLocalIso

/-! # Local cokernel length as length modulo the original scalar -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open BMSZ.AC.Orbit

variable {R L M N : Type} [CommRing R]
  [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (S : Submonoid R)

theorem scalar_length (s : R) :
    cokernel_length S (algebraMap R (Module.End R R) s) =
      Module.length (Localization S) (LocalizedModule S (R ⧸ Ideal.span {s})) := by
  have h : LinearMap.range (algebraMap R (Module.End R R) s) =
      (Ideal.span {s} : Ideal R) := by
    ext x
    rw [Ideal.mem_span_singleton]
    constructor <;> rintro ⟨y,hy⟩ <;> exact ⟨y,hy.symm⟩
  rw [cokernel_length,h]

/-- Read the localized length modulo the parameter through any
surjective map with kernel the image of multiplication by it. -/
theorem scalar_length_of_quotient {s : R} (q : M →ₗ[R] N)
    (hq : Function.Surjective q) (hk : ∀ y, q y = 0 ↔ ∃ x, s • x = y) :
    cokernel_length S (algebraMap R (Module.End R M) s) =
      Module.length (Localization S) (LocalizedModule S N) := by
  have h : LinearMap.range (algebraMap R (Module.End R M) s) = LinearMap.ker q := by
    ext y
    exact (hk y).symm
  rw [cokernel_length,h]
  exact localized_length_iso S (q.quotKerEquivOfSurjective hq)

end BMSZ.Orbit.Eigenflag
