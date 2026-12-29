import CombUnipotent.Homogeneous.SimpleBundle

/-! # Irreducibility under intertwining isomorphisms -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open scoped Classical Fibres

variable {α G ι : Type} [Group G] {U : α → Subgroup G} {r : G → ι → ℂ}

variable {i : α} {V : Type} [AddCommGroup V] [Module ℂ V]
  {ρ : U i →* Module.End ℂ V}

theorem SimpleFibre.of_equiv {W : Type} [AddCommGroup W] [Module ℂ W]
    {τ : U i →* Module.End ℂ W} (h : SimpleFibre ρ) (e : V ≃ₗ[ℂ] W)
    (he : ∀ g v, e (ρ g v) = τ g (e v)) : SimpleFibre τ := by
  have := h.1
  refine ⟨e.injective.nontrivial,fun P hP ↦ ?_⟩
  have ht : InvariantFibre ρ (P.comap e.toLinearMap) := by
    intro u x hx
    change e (ρ u x) ∈ P
    rw [he]
    exact hP u _ hx
  rcases h.2 _ ht with hc|hc
  · left
    apply le_bot_iff.mp
    intro y hy
    obtain ⟨x,rfl⟩ := e.surjective y
    have hx : x ∈ P.comap e.toLinearMap := hy
    rw [hc,Submodule.mem_bot] at hx
    rw [Submodule.mem_bot,hx,map_zero]
  right
  apply top_le_iff.mp
  intro y _
  obtain ⟨x,rfl⟩ := e.surjective y
  exact show x ∈ P.comap e.toLinearMap from hc.symm ▸ Submodule.mem_top

theorem SimpleFibre.equiv_iff {W : Type} [AddCommGroup W] [Module ℂ W]
    {τ : U i →* Module.End ℂ W} (e : V ≃ₗ[ℂ] W)
    (he : ∀ g v, e (ρ g v) = τ g (e v)) : SimpleFibre ρ ↔ SimpleFibre τ := by
  refine ⟨fun h ↦ h.of_equiv e he,fun h ↦ h.of_equiv e.symm ?_⟩
  intro g w
  apply e.injective
  rw [LinearEquiv.apply_symm_apply,he,LinearEquiv.apply_symm_apply]

theorem simple_scalar (ρ : U i →* Module.End ℂ ℂ) : SimpleFibre ρ := by
  refine ⟨inferInstance,fun P _ ↦ ?_⟩
  by_cases h : P = ⊥
  · exact Or.inl h
  obtain ⟨x,hx,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  right
  apply top_le_iff.mp
  intro y _
  have hy := P.smul_mem (y / x) hx
  rwa [smul_eq_mul,div_mul_cancel₀ _ h0] at hy

end BMSZ.Homogeneous
