import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowGradeRoots

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- All lower powers of the residual operator on the lift are nonzero. -/
theorem grade_strict [Nontrivial R] (e : AdjoinRoot ((X : R[X]) ^ a * q))
    (he : splitRow (X ^ a) q e = (1, 0)) (i : ℕ) (hi : i < a) :
    root ((X : R[X]) ^ a * q) ^ i * e ≠ 0 := by
  intro h
  have h' := congrArg (splitRow ((X : R[X]) ^ a) q) h
  rw [grade_roots e he i, map_zero] at h'
  have hr : root ((X : R[X]) ^ a) ^ i = 0 := congrArg Prod.fst h'
  have hn : mk ((X : R[X]) ^ a) ((X : R[X]) ^ i) ≠ 0 :=
    AdjoinRoot.mk_ne_zero_of_natDegree_lt (monic_X_pow a)
      (monic_X_pow i).ne_zero (by simpa only [natDegree_X_pow] using hi)
  rw [map_pow, mk_X] at hn
  exact hn hr

end BMSZ.AC.TypeA.Row
