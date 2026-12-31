import CombUnipotent.AC.RowPath

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- The central equation is the required nilpotent power. -/
theorem grade_special (u : Finset ι) (α : ι → R) (b : ι → ℕ) (a : ℕ) :
    equation u α b a 0 = (X : R[X]) ^ (a + ∑ i ∈ u, (b i + b i)) := by
  simp only [equation, wings, opposite, primary, zero_mul, neg_zero, map_zero, sub_zero, ← pow_add]
  rw [Finset.prod_pow_eq_pow_sum u (fun i => b i + b i) (X : R[X])]
  exact (pow_add X a _).symm

end BMSZ.AC.TypeA.Row
