import CombUnipotent.Orbit.Eigenflag.OpenGraphInclusion

/-! # The completion of the entire reduced image at the top point -/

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


/-- The point ideal at the central matrix, in coordinates centred
there before taking any principal open. -/
def image_origin (T : Module.End ℂ V) (xs : DualPart) (k : ℕ)
    (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) : Ideal (projected_ring T xs k b) :=
  (idealOfVars τ ℂ).map (Ideal.Quotient.mk (image_equations T xs k b))

/-- Completion of the entire reduced image at the centre. -/
abbrev image_completion (T : Module.End ℂ V) (xs : DualPart) (k : ℕ)
    (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) :=
  AdicCompletion (image_origin T xs k b) (projected_ring T xs k b)

/-- Completion of the class of an ambient polynomial. -/
def image_class (T : Module.End ℂ V) (xs : DualPart) (k : ℕ)
    (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) : MvPolynomial τ ℂ →ₐ[ℂ] image_completion T xs k b :=
  (IsScalarTower.toAlgHom ℂ (projected_ring T xs k b) _).comp
    (Ideal.Quotient.mkₐ ℂ (image_equations T xs k b))

omit [FiniteDimensional ℂ V] in
theorem image_origin_contraction [Finite τ] {p : projected_open T xs k b t →ₐ[ℂ] ℂ}
    (hp : ∀ f, p (projected_class T xs k b t f) = aeval (b 0) f) :
    image_origin T xs k b = (RingHom.ker p.toRingHom).under (projected_ring T xs k b) := by
  have hv (f) : f ∈ idealOfVars τ ℂ ↔ p (projected_class T xs k b t f) = 0 := by
    rw [hp, _root_.map_zero]
    exact variables_test f
  apply le_antisymm
  · rw [image_origin, Ideal.map_le_iff_le_comap]
    exact fun f hf ↦ (hv f).mp hf
  · intro x hx
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.mem_map_of_mem _ ((hv f).mpr hx)

omit [FiniteDimensional ℂ V] in
theorem image_completion_open [Finite τ] {p : projected_open T xs k b t →ₐ[ℂ] ℂ}
    (hp : ∀ f, p (projected_class T xs k b t f) = aeval (b 0) f) :
    ∃ e : image_completion T xs k b ≃ₐ[ℂ]
        AdicCompletion (RingHom.ker p.toRingHom) (projected_open T xs k b t),
      ∀ f, e (image_class T xs k b f) = of _ _ (projected_class T xs k b t f) := by
  change ∃ e : AdicCompletion (image_origin T xs k b) (projected_ring T xs k b) ≃ₐ[ℂ] _,
    ∀ f : MvPolynomial τ ℂ, e (of _ _ (Ideal.Quotient.mk _ f)) =
      of _ _ (projected_class T xs k b t f)
  rw [image_origin_contraction hp]
  obtain ⟨e,he⟩ := completion_of_localization
    (Submonoid.powers (Ideal.Quotient.mk (image_equations T xs k b) t)) p
  exact ⟨e,fun f ↦ he (Ideal.Quotient.mk _ f)⟩

end BMSZ.Orbit.Eigenflag
