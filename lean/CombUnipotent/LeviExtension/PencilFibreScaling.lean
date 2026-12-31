import CombUnipotent.LeviExtension.PencilFibreKernel

/-! # The intertwining identity holds for all powers -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {W : Type} [AddCommGroup W] [Module ℂ W]
    (D N : End ℂ V) (S y : End ℂ W) (r : V ≃ₗ[ℂ] W)
    (n : ℕ) (a : ℂ)

/-- The intertwining identity holds for all powers. -/
theorem pencil_fibre_scaling (hy : ∀ x, y (r x) = r (N x)) (v : V) : (y ^ n) (r v) = r ((N ^ n) v) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, hy]

end BMSZ.Theory.LeviExtension.Effective
