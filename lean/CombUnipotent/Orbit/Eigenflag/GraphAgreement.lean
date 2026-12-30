import CombUnipotent.Orbit.Eigenflag.SeriesAgreement
import CombUnipotent.Orbit.Eigenflag.GraphFamily

/-! # Determination by common coordinates on a fixed branch -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open AdicCompletion

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
  {I : Ideal A} {σ : Type*} [Finite σ]

open MvPowerSeries

variable {ι D : Type*} [CommRing D] [Algebra K D]
  {v : A →ₐ[K] (ι → MvPowerSeries σ K)} {w : σ → A} {s : A}
  {g l : A →ₐ[K] D}

/-- Two maps through the same graph are equal once they agree
on the chosen common coordinates. -/
theorem GraphFamily.agree (hv : GraphFamily v w s)
    (p : D →ₐ[K] K) [IsHausdorff (RingHom.ker p.toRingHom) D]
    {r : minimalPrimes A} (hg : r.val ≤ RingHom.ker g.toRingHom)
    (hl : r.val ≤ RingHom.ker l.toRingHom) (h : ∀ i, g (w i) = l (w i)) :
    g = l := by
  obtain ⟨j,hj⟩ := hv.primes.le r.prop
  obtain ⟨f,hf,hs,_⟩ := hv.finite_section
  have he : g.comp f = l.comp f := by
    apply series_agreement p
    intro i
    rw [AlgHom.comp_apply,AlgHom.comp_apply,hf,h]
  apply AlgHom.ext
  intro a
  have ha : a - f (v a j) ∈ r.val := by
    rw [← hj,graph_kernel_mem,map_sub,Pi.sub_apply]
    exact sub_eq_zero.mpr (hs _ j).symm
  have h₁ : g (a - f (v a j)) = 0 := hg ha
  have h₂ : l (a - f (v a j)) = 0 := hl ha
  rw [map_sub,sub_eq_zero] at h₁ h₂
  exact h₁.trans ((DFunLike.congr_fun he (v a j)).trans h₂.symm)

end BMSZ.Orbit.Eigenflag
