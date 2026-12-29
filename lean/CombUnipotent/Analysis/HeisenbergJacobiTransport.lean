import CombUnipotent.Analysis.HeisenbergJacobiSmooth
import CombUnipotent.Analysis.HeisenbergCategory

/-!
# Changing the Fréchet model of the smooth oscillator

The polarization is imposed by scalar derivatives, so it is preserved in
both directions by any continuous linear intertwining isomorphism. This
transports the normalization without a choice of generator of the line.
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Jacobi
open SemidirectProduct
attribute [local instance] topology

variable {G E F : Type*} [Group G] [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [AddCommGroup F] [Module ℂ F] [UniformSpace F] (T : E ≃L[ℂ] F)

def transport (σ : G →* (E ≃L[ℂ] E)) : G →* (F ≃L[ℂ] F) where
  toFun g := (T.symm.trans (σ g)).trans T
  map_one' := by
    apply ContinuousLinearEquiv.ext
    funext x
    rw [map_one]
    exact T.apply_symm_apply x
  map_mul' g h := by
    apply ContinuousLinearEquiv.ext
    funext x
    rw [map_mul]
    change T (σ g (σ h (T.symm x))) = T (σ g (T.symm (T (σ h (T.symm x)))))
    rw [T.symm_apply_apply]

theorem transport_apply (σ : G →* (E ≃L[ℂ] E)) (g : G) (u : E) :
    transport T σ g (T u) = T (σ g u) := by
  change T (σ g (T.symm (T u))) = _
  rw [T.symm_apply_apply]

theorem transport_inverse (σ : G →* (E ≃L[ℂ] E)) :
    transport T.symm (transport T σ) = σ := by
  apply MonoidHom.ext
  intro g
  apply ContinuousLinearEquiv.ext
  funext x
  change T.symm (transport T σ g (T x)) = _
  rw [transport_apply,T.symm_apply_apply]

variable {l : ℕ} [TopologicalSpace G] {α : G →* MulAut (Point l)}
  {π : Point l →* (E ≃L[ℂ] E)} {τ : Point l →* (F ≃L[ℂ] F)}
  {σ : Point l ⋊[α] G →* (E ≃L[ℂ] E)}

theorem SmoothAction.transport (h : SmoothAction σ) : SmoothAction (Jacobi.transport T σ) where
  joint := T.continuous.comp (h.joint.comp
    (continuous_fst.prodMk (T.symm.continuous.comp continuous_snd)))
  smooth p hp u L := h.smooth p hp (T.symm u) (L.comp T.toContinuousLinearMap)

theorem intertwine_inverse (hT : ∀ a u, T (π a u) = τ a (T u)) (a : Point l) (u : F) :
    T.symm (τ a u) = π a (T.symm u) := by
  apply T.injective
  rw [T.apply_symm_apply,hT,T.apply_symm_apply]

theorem inVacuum_transport (hT : ∀ a u, T (π a u) = τ a (T u)) (u : E) :
    InVacuum τ (T u) ↔ InVacuum π u := by
  constructor
  · intro h v L
    have he := h v (L.comp T.symm.toContinuousLinearMap)
    simp only [← hT,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] at he
    exact he
  · intro h v L
    simp_rw [← hT]
    exact h v (L.comp T.toContinuousLinearMap)

/-- The prescribed restriction and action on the common kernel. -/
structure Normalized (π : Point l →* (E ≃L[ℂ] E)) (K : Set G) (χ : G → ℂ)
    (σ : Point l ⋊[α] G →* (E ≃L[ℂ] E)) : Prop where
  restrict : σ.comp inl = π
  vacuum : ∀ k ∈ K, ∀ u, InVacuum π u → σ (inr k) u = χ k • u

variable {K : Set G} {χ : G → ℂ}

omit [TopologicalSpace G] in
theorem Normalized.transport (hT : ∀ a u, T (π a u) = τ a (T u))
    (h : Normalized π K χ σ) : Normalized τ K χ (Jacobi.transport T σ) where
  restrict := by
    apply MonoidHom.ext
    intro a
    apply ContinuousLinearEquiv.ext
    funext x
    obtain ⟨u,rfl⟩ := T.surjective x
    rw [MonoidHom.comp_apply,transport_apply,← hT,← h.restrict]
    rfl
  vacuum k hk x hx := by
    obtain ⟨u,rfl⟩ := T.surjective x
    rw [transport_apply,h.vacuum k hk _ ((inVacuum_transport T hT u).mp hx),map_smul]

theorem unique_transport (hT : ∀ a u, T (π a u) = τ a (T u))
    (hs : SmoothAction σ) (hn : Normalized π K χ σ)
    (hu : ∀ σ', Normalized π K χ σ' → σ' = σ) :
    ∃! ρ : Point l ⋊[α] G →* (F ≃L[ℂ] F), Normalized τ K χ ρ ∧ SmoothAction ρ := by
  refine ⟨_,⟨hn.transport T hT,hs.transport T⟩,fun ρ hρ ↦ ?_⟩
  have he := hu _ (hρ.1.transport T.symm (intertwine_inverse T hT))
  rw [← he]
  exact (transport_inverse T.symm ρ).symm

end BMSZ.Analysis.Heisenberg.Jacobi
