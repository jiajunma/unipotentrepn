import CombUnipotent.AC.RowPath

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- A semi-invariant equation is killed by the negative root. -/
theorem grade_stable (k : R[X]) (h : p.comp (-X) = k * p) : aeval (-root p) p = 0 := by
  have hp : aeval (root p) p = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have h' := congrArg (aeval (root p)) h
  rw [Polynomial.aeval_comp, map_mul, hp, mul_zero] at h'
  simpa only [map_neg, aeval_X] using h'

end BMSZ.AC.TypeA.Row
