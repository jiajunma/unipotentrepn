import CombUnipotent.LeviExtension.PencilShortSeparation
import CombUnipotent.LeviExtension.CayleyPathDifference

/-! # The doubled pencil direction is separated from all commutators with T -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    (T : End ℂ V) (u v : V)

/-- The doubled pencil direction is separated from all commutators with T. -/
theorem pencil_short_tangent (he : Q.ε = 1) (ht : T ∈ Q.p) (hu : T u = 0) (hv : T v = 0) (hx : Q.B u u = 0) (hy : Q.B v v = 0) (hp : Q.B u v = 1) : ∀ Z : End ℂ V, -((Q.B v).smulRight u - (Q.B u).smulRight v : End ℂ V) - ((Q.B v).smulRight u - (Q.B u).smulRight v : End ℂ V) ≠ ⁅Z,T⁆ := by
  classical
  let A : End ℂ V := (Q.B v).smulRight u - (Q.B u).smulRight v
  change ∀ Z : End ℂ V, -A - A ≠ ⁅Z, T⁆
  intro Z h
  have hsep := pencil_short_separation T u v he ht hu hv hx hy hp
  have hEq : A - (-A) = ⁅-Z, T⁆ := by
    calc
      A - (-A) = -(-A - A) := by abel
      _ = -⁅Z, T⁆ := by rw [h]
      _ = ⁅-Z, T⁆ := by
        rw [Ring.lie_def, Ring.lie_def, neg_mul, mul_neg]
        abel
  exact hsep (-Z) hEq

end BMSZ.Theory.LeviExtension.Effective
