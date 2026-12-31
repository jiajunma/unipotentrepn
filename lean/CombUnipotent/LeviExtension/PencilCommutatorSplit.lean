import CombUnipotent.LeviExtension.PencilCommutatorPair
import CombUnipotent.LeviExtension.CayleyPathDifference

/-! # Commutator equality forces the tested pairing to vanish -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    (T A B : End ℂ V) (u v : V)

/-- Commutator equality forces the tested pairing to vanish. -/
theorem pencil_commutator_split (ht : T ∈ Q.g) (hu : T (T u) = 0) (hv : T (T v) = 0) (hb : Q.B (T u) v ≠ 0) (ha : (A - B) u = u) (he : (A - B) (T u) = T u) : ∀ Z : End ℂ V, A - B ≠ ⁅Z, T⁆ := by
  intro Z h
  have hp : Q.B (T u) v = Q.B u (T v) := by
    have hp0 := pencil_commutator_pair T u v ht hu hv Z
    rw [← h] at hp0
    simpa [ha, he] using hp0
  apply hb
  have hsum : Q.B (T u) v + Q.B u (T v) = 0 := ht u v
  rw [← hp] at hsum
  have htwo : (2 : ℂ) * Q.B (T u) v = 0 := by
    simpa [two_mul] using hsum
  exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)

end BMSZ.Theory.LeviExtension.Effective
