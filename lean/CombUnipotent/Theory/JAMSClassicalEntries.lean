import CombUnipotent.Theory.JAMSGramProducts

/-! # The reflected coordinate equations on the matrix Lie algebra -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem classical_entry {f : Family} {n : ℕ} (A : Mat n) :
    A ∈ skewAdjointMatricesLieSubalgebra (f.gram n) ↔ ∀ i j : Fin n, gramSign f i * A i j =
      -(gramSign f j * A j.rev i.rev) := by
  rw [AdjointSpace.mem_skew_iff]
  have hiff (i j : Fin n) :
      (Aᵀ * f.gram n) j i.rev = (f.gram n * (-A)) j i.rev ↔
        gramSign f i * A i j = -(gramSign f j * A j.rev i.rev) := by
    simp only [mul_gram_entry, gram_mul_entry, Matrix.transpose_apply, Matrix.neg_apply, mul_neg,
      mul_comm (A i j)]
  constructor
  · intro h i j
    exact (hiff i j).mp (congrArg (fun M : Mat n => M j i.rev) h)
  · intro h
    apply Matrix.ext
    intro j k
    have h' := (hiff k.rev j).mpr (h k.rev j)
    simpa only [Fin.rev_rev] using h'

theorem coordinate_diagonal_commutes {f : Family} {n : ℕ} {x y : f.Lie n} (hx : x.val.IsDiag) (hy :
    y.val.IsDiag) :
    ⁅x,y⁆ = 0 := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  rw [diagonal_bracket_entry x y hy i j]
  by_cases hij : i = j
  · subst j
    simp
  · rw [hx hij]
    simp

theorem diagonal_detects {f : Family} {n : ℕ} {x y : f.Lie n} (hy : y.val.IsDiag) (hs :
    Function.Injective (fun i ↦ y.val i i)) (hb : (⁅x,y⁆ : f.Lie n).val.IsDiag) :
    x.val.IsDiag := by
  intro i j hij
  have h : (⁅x,y⁆ : f.Lie n).val i j = 0 := hb hij
  rw [diagonal_bracket_entry x y hy i j] at h
  exact (mul_eq_zero.mp h).resolve_left (fun hz ↦ hij (hs (sub_eq_zero.mp hz)).symm)

end BMSZ.Theory.Paper.JAMS.Family
