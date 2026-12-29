import CombUnipotent.Orbit.Eigenflag.ImageCompletion

/-! # A power bound on the completion of the whole projected image -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {L : Fin k → Dual ℂ V} {v : Fin k → V}
  {p : Brackets V k} {Q : Submodule ℂ V}
  {r : (V ⧸ P) →ₗ[ℂ] V} {w : P →ₗ[ℂ] V ⧸ P}


open MvPolynomial

variable {τ σ ι : Type}
  {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)} {d : Brackets V k ≃ₗ[ℂ] (σ → ℂ)}
  {e : ChartSpace C P ≃ₗ[ℂ] (ι → ℂ)}
  {y : ChartSpace C P}
  {x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ} {z : σ → ℂ}


open AdicCompletion

variable {t : MvPolynomial τ ℂ}

variable {δ : Type}
  {q : C.g →ₗ[ℂ] orbit_directions C T}
  {u : orbit_directions C T ≃ₗ[ℂ] (δ → ℂ)} {W : Option δ → MvPolynomial τ ℂ}


variable [Finite τ] [Finite δ]

/-- The image completion embeds in the product of its formal
branches. A uniform power of the scalar clears every denominator. -/
theorem image_graph_inclusion
    (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs))
    (hq : ∀ a : orbit_directions C T, q ⟨a,directions_le ht a.prop⟩ = a)
    (hw : linear_model b (parameter_coordinates u) (orbit_base_projection q) W) :
    ∃ v : image_completion T xs k b →ₐ[ℂ] (central_planes C T xs k → MvPowerSeries (Option δ) ℂ),
      Function.Injective v ∧
      (∃ n, power_bound v.toRingHom (image_class T xs k b (W none)) n) ∧
      ∀ i P, v (image_class T xs k b (W i)) P = MvPowerSeries.X i := by
  let : FiniteDimensional ℂ (Brackets V k) := brackets_finite (V := V) k
  let d := (Module.finBasis ℂ (Brackets V k)).equivFun
  obtain ⟨L,t,s,hr,h,hs,hf,hi,ha⟩ :=
    finite_image_inclusion b d hp h₂ he ht (top_columns hp hk h₂ hc)
  have hs' : s = W none := base_model_scalar hw fun a ↦ by
    rw [hs,base_pair_eval]
  rw [hs'] at ha
  obtain ⟨p,v,hp',hv,⟨n,hn⟩,hg⟩ := open_graph_inclusion hp hk h₂ he ht hc h hr hf hi ha hq hw
  obtain ⟨e,he⟩ := image_completion_open hp'
  refine ⟨v.comp e.toAlgHom,hv.comp e.injective,⟨n,fun a ↦ ?_⟩,fun i P ↦ ?_⟩
  · obtain ⟨z,hz⟩ := hn a
    refine ⟨e.symm z,?_⟩
    change v (e (e.symm z)) = v (e (image_class T xs k b (W none))) ^ n * a
    rw [e.apply_symm_apply,he]
    exact hz
  · change v (e (image_class T xs k b (W i))) P = _
    rw [he,hg]

end BMSZ.Orbit.Eigenflag
