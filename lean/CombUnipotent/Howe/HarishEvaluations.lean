import CombUnipotent.Howe.HarishCoefficient

/-! # Both triangular evaluations, with a common shift by the half sum -/

noncomputable section
namespace BMSZ.Theory.Paper.JAMS.Family
open Module Matrix BMSZ.Counting.Continuation.AV
open BMSZ.Howe.JointTest AdjointSpace UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {f : Family} {n : ℕ}

open BMSZ.Theory.GoodOscillator

theorem flagExchange_diagonal (hc : classicalSize f n) (H : matrixDiagonal f n) :
    onLie (flagExchange hc) H.val = -H.val := by
  apply Subtype.ext
  rw [flagExchange_apply]
  have hd := Matrix.IsDiag.diagonal_diag (show H.val.val.IsDiag from H.prop)
  change -H.val.valᵀ = -H.val.val
  rw [← hd,Matrix.diagonal_transpose]

variable (j : Fin (n/2) → Fin n) (l : List ℂ)

def matrixEvaluations (hc : classicalSize f n) : (matrixTriangle f j).Evaluations l where
  forward := vermaValue (indexWeight f j l)
  backward := (vermaValue (indexWeight f j l)).comp
    (f.fullAction n (flagExchange hc)).toLinearMap
  first := vermaValue_one _
  second := by
    change vermaValue _ (f.fullAction n _ 1) = 1
    rw [map_one,vermaValue_one]
  pos p x := by
    obtain ⟨u,h,e⟩ := p.prop
    rw [← e]
    exact vermaValue_upper _ (x := u) h x
  neg m x := by
    obtain ⟨u,h,e⟩ := m.prop
    rw [← e]
    exact vermaValue_lower _ (x := u) h x
  opposite_pos p x := by
    obtain ⟨u,h,e⟩ := p.prop
    change vermaValue _ (f.fullAction n _ (p.val * x)) = 0
    change ι ℂ u = p.val at e
    rw [← e,map_mul,fullAction_gen]
    apply vermaValue_lower
    rw [flagExchange_apply]
    intro a b hab
    exact neg_eq_zero.mpr (h b a hab)
  opposite_neg m x := by
    obtain ⟨u,h,e⟩ := m.prop
    change vermaValue _ (f.fullAction n _ (x * m.val)) = 0
    change ι ℂ u = m.val at e
    rw [← e,map_mul,fullAction_gen]
    apply vermaValue_upper
    rw [flagExchange_apply]
    intro a b hab
    exact neg_eq_zero.mpr (h b a hab)
  shift t x := by
    have he : ι ℂ (diagonalRead f n t).val = t.val := diagonalRead_val t
    rw [← he,vermaValue_right,matrixTriangle_weight]
    rfl
  opposite_shift t x := by
    have he : ι ℂ (diagonalRead f n t).val = t.val := diagonalRead_val t
    change vermaValue _ (f.fullAction n _ (t.val * x)) =
      _ * vermaValue _ (f.fullAction n _ x)
    rw [← he,map_mul,fullAction_gen,flagExchange_diagonal,map_neg,neg_mul,map_neg,
      vermaValue_left,Triangle.weight_neg,matrixTriangle_weight,LinearMap.sub_apply,
      ← neg_mul,neg_sub,sub_eq_neg_add]
    rfl

end BMSZ.Theory.Paper.JAMS.Family
