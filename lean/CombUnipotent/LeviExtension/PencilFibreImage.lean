import CombUnipotent.LeviExtension.PencilFibreTest
import CombUnipotent.LeviExtension.PencilFibreScaling
import CombUnipotent.LeviExtension.PencilFibreKernel

/-! # Compatibility of the three fibre conditions under the linear equivalence -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {W : Type} [AddCommGroup W] [Module ℂ W]
    (D N : End ℂ V) (S y : End ℂ W) (r : V ≃ₗ[ℂ] W)
    (n : ℕ) (a : ℂ)

/-- Compatibility of the three fibre conditions under the linear equivalence -/
theorem pencil_fibre_image (hs : ∀ x, S (r x) = r (D x)) (hy : ∀ x, y (r x) = r (N x)) (v : V) : r v ∈ pencilFibreKernel S y n a ↔ v ∈ pencilFibreKernel D N n a := by
  have hpow : ∀ k : ℕ, ∀ x : V, (y ^ k) (r x) = r ((N ^ k) x) := by
    intro k
    induction k with
    | zero =>
        intro x
        simp
    | succ k ih =>
        intro x
        rw [pow_succ, pow_succ]
        change (y ^ k) (y (r x)) = r ((N ^ k) (N x))
        rw [hy x, ih (N x)]
  have hk : y (r v) = 0 ↔ N v = 0 := by
    rw [hy v]
    constructor
    · intro h
      apply r.injective
      simpa using h
    · intro h
      rw [h, map_zero]
  have he : S (r v) = a • r v ↔ D v = a • v := by
    rw [hs v]
    constructor
    · intro h
      apply r.injective
      rw [map_smul]
      exact h
    · intro h
      rw [h, map_smul]
  have hr : (∃ u, (y ^ n) u = r v) ↔ ∃ u, (N ^ n) u = v := by
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨x, hx⟩ := r.surjective w
      refine ⟨x, ?_⟩
      apply r.injective
      rw [← hpow n x, hx, hw]
    · rintro ⟨x, hx⟩
      refine ⟨r x, ?_⟩
      rw [hpow n x, hx]
  simp only [pencilFibreKernel, Submodule.mem_inf, LinearMap.mem_ker,
    Module.End.mem_eigenspace_iff, LinearMap.mem_range, and_assoc]
  rw [hk, he, hr]

end BMSZ.Theory.LeviExtension.Effective
