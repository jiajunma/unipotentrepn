import CombUnipotent.AC.RowPath

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- A polynomial vanishes simultaneously exactly when the product divides it. -/
theorem row_detect (h : IsCoprime p q) (t : R[X]) : mk p t = 0 ∧ mk q t = 0 ↔ p * q ∣ t := by
  simp only [AdjoinRoot.mk_eq_zero]
  constructor
  · rintro ⟨hp, hq⟩
    exact h.mul_dvd hp hq
  · intro ht
    exact ⟨dvd_trans (dvd_mul_right p q) ht, dvd_trans (dvd_mul_left q p) ht⟩

end BMSZ.AC.TypeA.Row
