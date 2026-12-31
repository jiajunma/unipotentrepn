import CombUnipotent.LeviExtension.PencilStringRealization

/-! # Powers of the shift vanish beyond the column range -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Powers of the shift vanish beyond the column range. -/
theorem pencil_column_limit (n a : ℕ) (x : Fin (n+1) → V) (j : Fin (n+1)) (h : n+1 ≤ j.val + a) :
    (shift n ^ a) x j = 0 := by
  revert j
  induction a with
  | zero =>
      intro j h
      have hj := j.isLt
      exfalso
      omega
  | succ a ih =>
      intro j h
      rw [pow_succ', Module.End.mul_apply]
      revert h
      refine Fin.lastCases ?_ (fun i => ?_) j
      · intro h
        exact StringSpace.last _
      · intro h
        rw [StringSpace.cast]
        apply ih i.succ
        change n + 1 ≤ i.val + (a + 1) at h
        change n + 1 ≤ i.val + 1 + a
        omega

end BMSZ.Theory.LeviExtension.Effective
