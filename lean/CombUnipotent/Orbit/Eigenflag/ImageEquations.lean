import CombUnipotent.Orbit.Eigenflag.SliceKernel

/-! # The vanishing ideal of the projected eigenflag family -/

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

/-- Vanishing ideal of the full projected incidence. -/
def image_equations (T : Module.End ℂ V) (xs : DualPart) (k : ℕ)
    (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) : Ideal (MvPolynomial τ ℂ) :=
  ⨅ y : incidence_image C T xs k, RingHom.ker (aeval (b y.val)).toRingHom

omit [FiniteDimensional ℂ V] in
theorem mem_image_equations :
    q ∈ image_equations T xs k b ↔
      ∀ y ∈ incidence_image C T xs k, aeval (b y) q = 0 := by
  rw [image_equations,Ideal.mem_iInf]
  exact ⟨fun h y hy ↦ h ⟨y,hy⟩,fun h y ↦ h y.val y.prop⟩

omit [FiniteDimensional ℂ V] in
theorem image_le_slice_kernel [Finite σ] :
    image_equations T xs k b ≤
      RingHom.ker (algebraMap (MvPolynomial τ ℂ) (flag_ring T xs b d L)) := by
  intro p hp
  apply mem_slice_kernel.mpr
  intro y u hu
  obtain ⟨_,P,hi,_⟩ := flag_slice_data hu
  have he := mem_image_equations.mp hp (base_pair b y) ⟨P,hi⟩
  rwa [eval_base_pair] at he

theorem image_point [Finite τ] (ht : T ∈ C.g) :
    image_equations T xs k b ≤ RingHom.ker x.toRingHom ↔
      base_pair b x ∈ incidence_image C T xs k := by
  constructor
  · intro hx
    apply incidence_image_hull (b := b) ht
    intro p hp
    rw [eval_base_pair]
    exact hx (mem_image_equations.mpr hp)
  · intro hx p hp
    have hw := mem_image_equations.mp hp (base_pair b x) hx
    rw [eval_base_pair] at hw
    exact hw

end BMSZ.Orbit.Eigenflag
