import CombUnipotent.LeviExtension.PencilCommutatorZero
import CombUnipotent.LeviExtension.CayleyPathDifference

/-! # A short-block pairing separates the pencil difference from every commutator -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    (T A B : End ℂ V) (u v : V)

/-- A short-block pairing separates the pencil difference from every commutator. -/
theorem pencil_commutator_separation (ht : T ∈ Q.g) (hu : T u = 0) (hv : T v = 0)
    (hb : Q.B u v ≠ 0) (ha : (A - B) u = (2 : ℂ) • u) :
    ∀ Z : End ℂ V, A - B ≠ ⁅Z, T⁆ := by
  intro Z hC
  have h0 : Q.B (⁅Z, T⁆ u) v = 0 :=
    pencil_commutator_zero (Q := Q) (T := T) (u := u) (v := v) ht hu hv Z
  have hpair : Q.B ((A - B) u) v = 0 := by
    rw [hC]
    exact h0
  have htwo : (2 : ℂ) * Q.B u v = 0 := by
    simpa [ha, smul_eq_mul] using hpair
  exact (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hb) htwo

end BMSZ.Theory.LeviExtension.Effective
