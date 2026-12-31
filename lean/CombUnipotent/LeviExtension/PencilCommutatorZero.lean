import CombUnipotent.LeviExtension.CayleyPathDifference

/-! # The pencil commutator vanishes on the short block -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    (T A B : End ℂ V) (u v : V)

/-- The pencil commutator vanishes on the short block. -/
theorem pencil_commutator_zero (ht : T ∈ Q.g) (hu : T u = 0) (hv : T v = 0) :
    ∀ Z : End ℂ V, Q.B (⁅Z,T⁆ u) v = 0 := by
  intro Z
  have h2 : Q.B (T (Z u)) v = 0 := by
    have h := ht (Z u) v
    simpa [hv] using h
  change Q.B (Z (T u) - T (Z u)) v = 0
  rw [map_sub]
  simp [hu, h2]

end BMSZ.Theory.LeviExtension.Effective
