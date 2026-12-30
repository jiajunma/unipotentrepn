import CombUnipotent.Orbit.Eigenflag.GraphAgreement

/-! # Equivariance of the common graph section -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open MvPowerSeries
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {ι σ : Type*} {v : A →ₐ[K] (ι → MvPowerSeries σ K)} {w : σ → A} {s : A}

/-- The action on every factor determines the action on the section. -/
theorem graph_section_action (hv : GraphFamily v w s) {e : A →ₐ[K] A}
    {u : MvPowerSeries σ K →ₐ[K] MvPowerSeries σ K} {π : ι → ι}
    (he : ∀ a i, v (e a) i = u (v a (π i)))
    {g : MvPowerSeries σ K →ₐ[K] A}
    (hg : common_section v.toRingHom g.toRingHom) (z : MvPowerSeries σ K) :
  e (g z) = g (u z) := by
  apply hv.injective
  funext i
  have h : ∀ y j, v (g y) j = y := hg
  rw [he, h, h]

end BMSZ.Orbit.Eigenflag
