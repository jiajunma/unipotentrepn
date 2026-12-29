import CombUnipotent.Orbit.Eigenflag.ImageEquations
import CombUnipotent.Orbit.Eigenflag.ClearingIdeal

/-! # The ideal of coordinate denominators on the ambient base -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


open MvPolynomial

variable {τ σ : Type}
  {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)} {d : Brackets V k ≃ₗ[ℂ] (σ → ℂ)}
  {L : Fin k → Dual ℂ V} {x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ} {z : σ → ℂ}

variable {r s q : MvPolynomial τ ℂ}

/-- The chosen principal open lies in the common bracket chart. -/
def separates_over (T : Module.End ℂ V) (xs : DualPart)
    (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) (L : Fin k → Dual ℂ V) (r : MvPolynomial τ ℂ) : Prop :=
  ∀ x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ, x r ≠ 0 →
    covers_flags C (T + (base_pair b x).1.val) xs (base_pair b x).2 L

/-- A base equation of the normalized slice becomes a global
equation of the projected family upon multiplication by r. -/
theorem separates_over.mul_mem [Finite σ] (h : separates_over T xs b L r)
    (hq : q ∈ RingHom.ker (algebraMap (MvPolynomial τ ℂ) (flag_ring T xs b d L))) :
    r*q ∈ image_equations T xs k b := by
  apply mem_image_equations.mpr
  intro y hy
  rw [map_mul]
  by_cases he : aeval (b y) r = 0
  · rw [he,zero_mul]
  have hi : base_pair b (aeval (b y)) ∈ incidence_image C T xs k :=
    by rwa [base_pair_eval]
  obtain ⟨z,hz⟩ := (flag_slice_project (d := d) (h _ he)).mpr hi
  rw [mem_slice_kernel.mp hq _ _ hz,mul_zero]

theorem coordinate_denominator [Finite τ] [Finite σ] (ht : T ∈ C.g)
    (h : separates_over T xs b L r) (hr : x r ≠ 0) (hs : (base_pair b x).2 ≠ 0) (i : σ) :
    ∃ u ∈ clearing_ideal (algebraMap (MvPolynomial τ ℂ) (flag_ring T xs b d L))
      (slice_coordinate T xs b d L i), x u ≠ 0 := by
  by_contra hn
  have hm : clearing_ideal (algebraMap (MvPolynomial τ ℂ) (flag_ring T xs b d L))
      (slice_coordinate T xs b d L i) ≤ RingHom.ker x.toRingHom :=
    fun u hu ↦ by_contra fun he ↦ hn ⟨u,hu,he⟩
  have hx := (image_point (k := k) (xs := xs) (b := b) (x := x) ht).mp
    ((image_le_slice_kernel.trans (ker_le_clearing _ _)).trans hm)
  obtain ⟨z,hz⟩ := (flag_slice_project (d := d) (h x hr)).mpr hx
  obtain ⟨u,hu,hc⟩ := recover_slice_coordinates hz hs
  obtain ⟨q,hq⟩ := hc i
  exact one_ne_zero (hu.symm.trans (hm (mem_clearing_ideal.mpr ⟨q,hq.symm⟩)))

end BMSZ.Orbit.Eigenflag
