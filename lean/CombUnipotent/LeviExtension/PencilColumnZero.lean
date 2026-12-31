import CombUnipotent.LeviExtension.PencilColumnLimit
import CombUnipotent.LeviExtension.PencilStringRealization

/-! # The residual power vanishes in both the zero and successor cases -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The residual power vanishes in both the zero and successor cases. -/
theorem pencil_column_zero (n : ℕ) : (pencilStringResidual (V := V) n)^n = (0 : End ℂ (Fin n → V)) := by
  induction n with
  | zero =>
      apply LinearMap.ext
      intro x
      apply funext
      intro j
      exact j.elim0
  | succ m ih =>
      change (shift m) ^ (m + 1) = (0 : End ℂ (Fin (m + 1) → V))
      apply LinearMap.ext
      intro x
      apply funext
      intro j
      have H : ∀ k : ℕ, ∀ j : Fin (m + 1), j.val + k > m →
          (((shift m) ^ k) x) j = 0 := by
        intro k
        induction k with
        | zero =>
            intro j hj
            have hj' := j.isLt
            omega
        | succ k ihk =>
            intro j hj
            have hpow : ((shift m) ^ (k + 1)) x =
                shift m (((shift m) ^ k) x) := by
              rw [pow_succ']
              rfl
            rw [hpow]
            revert hj
            refine Fin.lastCases ?_ (fun i => ?_) j
            · intro hj
              exact StringSpace.last _
            · intro hj
              rw [StringSpace.cast]
              apply ihk i.succ
              change i.val + (k + 1) > m at hj
              change (i.val + 1) + k > m
              omega
      exact H (m + 1) j (by omega)

end BMSZ.Theory.LeviExtension.Effective
