import CombUnipotent.Orbit.Eigenflag.PositiveBranches

/-! # Finiteness over the retained formal coordinates -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open MvPowerSeries

variable {A : Type*} [CommRing A] [Algebra ℂ A]
  {α β : Type} [Finite α] [Finite β]
  {g : MvPowerSeries (Option (α ⊕ β)) ℂ →ₐ[ℂ] A}
  {e : A →ₐ[ℂ] A}

/-- The common finite section descends to a finite map on the fixed
scheme even before removing any scalar torsion. -/
theorem finite_positive_section (hg : g.toRingHom.Finite)
    (he : ∀ z, e (g z) = g (signed_series α β z)) :
    ((Ideal.Quotient.mkₐ ℂ (difference_ideal e.toRingHom)).comp
      (g.comp (positive_section α β))).toRingHom.Finite := by
  let q := Ideal.Quotient.mkₐ ℂ (difference_ideal e.toRingHom)
  let r := positive_restriction α β
  let j := positive_section α β
  have eq : (q.comp (g.comp j)).toRingHom.comp r.toRingHom = q.toRingHom.comp g.toRingHom := by
    apply RingHom.ext
    intro z
    change q (g (j (r z))) = q (g z)
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub]
    have h : j (r z) - z ∈ difference_ideal (signed_series α β).toRingHom := by
      rw [signed_series_kernel]
      change r (j (r z) - z) = 0
      rw [map_sub,show r (j (r z)) = r z from positive_restriction_section α β _,sub_self]
    exact difference_comap (f := g.toRingHom) (u := e.toRingHom)
      (e := (signed_series α β).toRingHom) (fun a ↦ (he a).symm) h
  apply RingHom.Finite.of_comp_finite (f := r.toRingHom)
  rw [eq]
  exact (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp hg

end BMSZ.Orbit.Eigenflag
