import CombUnipotent.Orbit.Eigenflag.GraphFamily

/-! # A common section on the quotient by the kernel -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
variable {A D K : Type*} [CommRing A] [CommRing D] [Field K] [Algebra K A] [Algebra K D]
    {ι : Type*} {s : A} {t : D} {n : ℕ} {v : A →ₐ[K] (ι → D)}

/-- Each branch still splits after passage to the image. -/
theorem projected_common_section {g : D →ₐ[K] A} (hg : common_section v.toRingHom g.toRingHom) :
  common_section (Ideal.kerLiftAlg v).toRingHom (((Ideal.Quotient.mkₐ K (RingHom.ker v.toRingHom)).comp g).toRingHom) := by
  intro z i
  change (Ideal.kerLiftAlg v (Ideal.Quotient.mk _ (g z))) i = z
  rw [Ideal.kerLiftAlg_mk]
  exact hg z i

end BMSZ.Orbit.Eigenflag
