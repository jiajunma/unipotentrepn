import CombUnipotent.LeviExtension.PencilFibreKernel

/-! # Kernel, eigenspace, and range memberships give the equivalence -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {W : Type} [AddCommGroup W] [Module ℂ W]
    (D N : End ℂ V) (S y : End ℂ W) (r : V ≃ₗ[ℂ] W)
    (n : ℕ) (a : ℂ)

/-- Kernel, eigenspace, and range memberships give the equivalence. -/
theorem pencil_fibre_test (D N : End ℂ V) (n : ℕ) (a : ℂ) (x : V) : x ∈ pencilFibreKernel D N n a ↔ N x = 0 ∧ D x = a • x ∧ ∃ u, (N ^ n) u = x := by simp only [pencilFibreKernel, Submodule.mem_inf, LinearMap.mem_ker, Module.End.mem_eigenspace_iff, LinearMap.mem_range, and_assoc]

end BMSZ.Theory.LeviExtension.Effective
