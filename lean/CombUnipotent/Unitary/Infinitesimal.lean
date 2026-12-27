import CombUnipotent.Orbit.Neutral
import CombUnipotent.Fock.Scope

/-! # The doubled infinitesimal character and the extra string at a theta step -/

noncomputable section

namespace BMSZ.Theory.UnitaryLift
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open Module LinearMap


/-- Double the infinitesimal character to keep all entries integral.
A column of the orbit in the Lie algebra is a row of the dual orbit. -/
def row : ℕ → Multiset ℤ
  | 0 => 0
  | n+1 => (Finset.univ : Finset (Fin (n+1))).val.map StringSpace.twice

def parameter : DualPart → Multiset ℤ
  | [] => 0
  | a::xs => row a + parameter xs

theorem row_neg (a : ℕ) : (row a).map Neg.neg = row a := by
  cases a with
  | zero => rfl
  | succ n =>
    let u := (Finset.univ : Finset (Fin (n+1))).val
    have he : u.map Fin.revPerm.toEmbedding = u := by
      rw [show u = (Finset.univ : Finset (Fin (n+1))).val from rfl,← Finset.map_val,
        Finset.map_univ_equiv]
    calc
      _ = (u.map Fin.revPerm.toEmbedding).map StringSpace.twice := by
        rw [row,Multiset.map_map,Multiset.map_map]
        exact Multiset.map_congr rfl (fun i _ ↦ (StringSpace.twice_rev i).symm)
      _ = _ := by rw [he]; rfl

theorem dual_parameter (xs : DualPart) : (parameter xs).map Neg.neg = parameter xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [parameter,Multiset.map_add,row_neg,ih]

theorem row_length (a : ℕ) : (row a).card = a := by
  cases a with
  | zero => rfl
  | succ n => simp [row]

theorem size (xs : DualPart) : (parameter xs).card = xs.sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [parameter,Multiset.card_add,row_length,ih,List.sum_cons]

theorem theta_parameter (t : PUP) (h : t.shape.colLens ≠ []) :
    row (t.shape.card - t.descend.shape.card) +
      (parameter t.descend.shape.colLens).map Neg.neg = parameter t.shape.colLens := by
  rw [dual_parameter,← YoungDiagram.sum_colLens_eq_card,← YoungDiagram.sum_colLens_eq_card,
    show t.descend.shape.colLens = t.shape.colLens.tail from shift_cols t.shape]
  cases he : t.shape.colLens with
  | nil => exact (h he).elim
  | cons a xs => simp [parameter]

end BMSZ.Theory.UnitaryLift
