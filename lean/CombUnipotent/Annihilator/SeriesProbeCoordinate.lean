import CombUnipotent.Annihilator.SeriesSignCube
import CombUnipotent.Annihilator.SeriesProbeRows

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
variable {τ Λ Δ β : Type}

/-- Coordinate projection on independent residual functions. -/
theorem probe_coordinate (χ : β → τ → ℂ)
    (hi : LinearIndependent ℂ χ)
    (b : β) :
    ∃ g : (τ → ℂ) →ₗ[ℂ] ℂ, ∀ j, g (χ j) = if j = b then 1 else 0 := by
  classical
  let P := Submodule.span ℂ (Set.range χ)
  let f : P →ₗ[ℂ] ℂ := (Finsupp.lapply b).comp hi.repr
  obtain ⟨g, hg⟩ := LinearMap.exists_extend f
  refine ⟨g, fun j => ?_⟩
  let y : P := ⟨χ j, Submodule.subset_span ⟨j, rfl⟩⟩
  have hy := hi.repr_eq_single j y rfl
  have hg' := LinearMap.congr_fun hg y
  change g (χ j) = (hi.repr y) b at hg'
  rw [hy] at hg'
  rw [hg']
  by_cases h : j = b
  · subst j
    simp
  · have h' : b ≠ j := fun h' => h h'.symm
    simp [Finsupp.single_apply, h, h']

end BMSZ.Counting.Continuation.AV.Packet
