import CombUnipotent.LeviExtension.CayleyPathDifference

/-! # The two-step commutator identity holds -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    (T A B : End ℂ V) (u v : V)

/-- The two-step commutator identity holds. -/
theorem pencil_commutator_pair (ht : T ∈ Q.g) (hu : T (T u) = 0) (hv : T (T v) = 0) (Z : End ℂ V) : Q.B (⁅Z,T⁆ (T u)) v = Q.B (⁅Z,T⁆ u) (T v) := by
  have h1 := ht (Z (T u)) v
  have h2 := ht (Z u) (T v)
  change Q.B (Z (T (T u)) - T (Z (T u))) v =
    Q.B (Z (T u) - T (Z u)) (T v)
  simp [hu, hv] at h2 ⊢
  linear_combination -h1 + h2

end BMSZ.Theory.LeviExtension.Effective
