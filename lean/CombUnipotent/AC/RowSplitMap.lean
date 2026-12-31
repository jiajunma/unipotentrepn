import CombUnipotent.AC.RowPath

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- Every quotient of a primary decomposition sends a polynomial to its remainder. -/
theorem row_map (h : q ∣ p) (t : R[X]) :
    algHomOfDvd R p q h (mk p t) = mk q t := by
  rw [← AdjoinRoot.aeval_eq, ← AdjoinRoot.aeval_eq,
    ← Polynomial.aeval_algHom_apply, AdjoinRoot.algHomOfDvd_root (R := R) p q h]

end BMSZ.AC.TypeA.Row
