import CombUnipotent.Orbit.Eigenflag.UniqueTensor
import CombUnipotent.Orbit.Eigenflag.ChartDenominator

/-! # Actual planes index the central normalized fibre -/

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

/-- The indexing type of actual flags. -/
abbrev central_planes (C : ClassicalSpace V) (T : Module.End ℂ V) (xs : DualPart) (k : ℕ) :=
  {P : Submodule ℂ V // admissible C T xs k P}

omit [FiniteDimensional ℂ V] in
theorem separates_over.centre (h : separates_over T xs b L r)
    (hr : aeval (b 0) r = 1) : covers_flags C T xs 0 L := by
  have hc := h (aeval (b 0)) (hr ▸ one_ne_zero)
  rw [base_pair_eval,Prod.fst_zero,Prod.snd_zero,Submodule.coe_zero,add_zero] at hc
  exact hc

omit [FiniteDimensional ℂ V] in
theorem flag_slice_centre [Finite σ] (ht : T ∈ C.g) :
    (aeval (b 0),z) ∈ flag_slice T xs b d L ↔
      d.symm z L = 1 ∧ ∃ P : central_planes C T xs k, plane_line P.val (d.symm z) := by
  constructor
  · intro hz
    obtain ⟨he,P,hi,hp⟩ := flag_slice_data hz
    rw [base_pair_eval,Prod.fst_zero,Prod.snd_zero,Submodule.coe_zero,add_zero] at hi
    exact ⟨he,⟨P,(incidence_zero ht).mp hi⟩,hp⟩
  · rintro ⟨he,P,hp⟩
    apply flag_slice_iff.mpr
    rw [base_pair_eval,Prod.fst_zero,Prod.snd_zero,Submodule.coe_zero,add_zero]
    exact ⟨Or.inr ⟨P.val,(incidence_zero ht).mpr P.prop,hp⟩,he⟩

theorem normalized_fibre [Finite σ] (ht : T ∈ C.g)
    (h : covers_flags C T xs 0 L)
    (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) (d : Brackets V k ≃ₗ[ℂ] (σ → ℂ)) :
    ∃ f : central_planes C T xs k → (σ → ℂ),
      (∀ P, plane_line P.val (d.symm (f P)) ∧ d.symm (f P) L = 1) ∧
      Function.Injective f ∧
      ∀ z, (aeval (b 0),z) ∈ flag_slice T xs b d L ↔ ∃ P, f P = z := by
  choose p hp using fun P : central_planes C T xs k ↦
    ((h P.val ((incidence_zero ht).mpr P.prop)).unique_tensor P.prop.2.1).exists
  let f := fun P ↦ d (p P)
  have hf (P) : plane_line P.val (d.symm (f P)) ∧ d.symm (f P) L = 1 := by
    rw [show f P = d (p P) from rfl,d.symm_apply_apply]
    exact hp P
  refine ⟨f,hf,?_,fun z ↦ ?_⟩
  · intro P Q he
    exact Subtype.ext ((hp P).1.unique_plane
      ((d.injective he).symm ▸ (hp Q).1) (hp P).2)
  · rw [flag_slice_centre ht]
    constructor
    · rintro ⟨he,P,hP⟩
      exact ⟨P,d.symm.injective ((hf P).1.unique_normalized (hf P).2 hP he)⟩
    · rintro ⟨P,rfl⟩
      exact ⟨(hf P).2,P,(hf P).1⟩

end BMSZ.Orbit.Eigenflag
