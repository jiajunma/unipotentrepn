import CombUnipotent.Homogeneous.BundleExact

/-! # Regular actions on all invariant subspaces of a stabilizer fibre -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open scoped Classical Fibres

variable {α G ι : Type} [Group G] {U : α → Subgroup G} {r : G → ι → ℂ}

variable {i : α} {V : Type} [AddCommGroup V] [Module ℂ V]
  {ρ : U i →* Module.End ℂ V}

def InvariantFibre (ρ : U i →* Module.End ℂ V) (P : Submodule ℂ V) : Prop :=
  ∀ u : U i, ∀ v ∈ P, ρ u v ∈ P

def SimpleFibre (ρ : U i →* Module.End ℂ V) : Prop :=
  Nontrivial V ∧ ∀ P, InvariantFibre ρ P → P = ⊥ ∨ P = ⊤

theorem invariant_restriction [FiniteDimensional ℂ V] (h : Stabilizer.Polynomial U r ρ)
    {P : Submodule ℂ V} (hP : InvariantFibre ρ P) :
    ∃ (m : ℕ) (τ : U i →* Module.End ℂ (Vec m)) (j : Vec m →ₗ[ℂ] V),
      Stabilizer.Polynomial U r τ ∧ Function.Injective j ∧ range j = P ∧
      ∀ u v, j (τ u v) = ρ u (j v) := by
  obtain ⟨m,j,l,hj,hl⟩ := subspace_coordinates P
  have hi : Function.Injective j := Function.LeftInverse.injective (show Function.LeftInverse l j from hl)
  have he (u : U i) (v : Vec m) : j (l (ρ u (j v))) = ρ u (j v) := by
    have hv := hP u (j v) (hj ▸ mem_range_self j v)
    rw [← hj] at hv
    obtain ⟨w,hw⟩ := hv
    rw [← hw,hl]
  let τ : U i →* Module.End ℂ (Vec m) := {
    toFun u := l ∘ₗ ρ u ∘ₗ j
    map_one' := by
      apply LinearMap.ext
      intro v
      rw [map_one]
      exact hl v
    map_mul' u w := by
      apply LinearMap.ext
      intro v
      change l (ρ (u*w) (j v)) = l (ρ u (j (l (ρ w (j v)))))
      rw [map_mul,he]
      rfl }
  refine ⟨m,τ,j,?_,hi,hj,he⟩
  intro v
  obtain ⟨F,hF,hv⟩ := h (j v)
  exact ⟨_,hF.post l,fun u ↦ congrArg l (hv u)⟩

end BMSZ.Homogeneous
