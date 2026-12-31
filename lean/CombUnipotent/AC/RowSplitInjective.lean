import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowSplitPair

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- The two remainders determine the row at coprime factors. -/
theorem row_injective (h : IsCoprime p q) : Function.Injective (splitRow p q) := by
  intro x y
  refine AdjoinRoot.induction_on (p * q) x (fun f => ?_)
  refine AdjoinRoot.induction_on (p * q) y (fun g => ?_)
  intro hxy
  rw [row_pair p q f, row_pair p q g] at hxy
  apply AdjoinRoot.mk_eq_mk.mpr
  apply h.mul_dvd
  · exact AdjoinRoot.mk_eq_mk.mp (congrArg Prod.fst hxy)
  · exact AdjoinRoot.mk_eq_mk.mp (congrArg Prod.snd hxy)

end BMSZ.AC.TypeA.Row
