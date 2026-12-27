import CombUnipotent.Theory.SplitVoganCharacter

/-! # Exact comparison of the two real Weyl actions -/

noncomputable section

namespace BMSZ.Theory.SplitVogan
open Analysis (Kind)
open Counting Counting.BlockSigns
open scoped Classical

open GLPrincipal (term term_eq term_mul sgn sgn_eq)
variable {s : Kind} {n : ℕ} {x y : Param (Fin n)}

variable {g : SignedPerm (Fin n)}

def moved (g : SignedPerm (Fin n)) (x : Param (Fin n)) : Param (Fin n) where
  δ j := x.δ (g.π.symm j)
  twice j := if g.ε (g.π.symm j) = 1 then x.twice (g.π.symm j) else -x.twice (g.π.symm j)

theorem carries (g : SignedPerm (Fin n)) (x : Param (Fin n)) :
    Carries g x (moved g x) := by
  intro i
  rcases g.signs i with hg|hg <;> norm_num [moved,hg]

theorem term_move (h : Carries g x y) (a : Torus n) (i : Fin n) :
    term x i (pull g a i).val = term y (g.π i) (a (g.π i)).val := by
  obtain ⟨hd,ht⟩ := h i
  rcases g.signs i with hg|hg
  · rw [hg,one_mul,Int.cast_inj] at ht
    rw [pull_apply,ite_eq_left hg,term_eq,term_eq,hd,ht]
  have hn : g.ε i ≠ 1 := by norm_num [hg]
  rw [hg,neg_one_mul,← Int.cast_neg,Int.cast_inj] at ht
  rw [pull_apply,ite_eq_right hn,Units.val_inv_eq_inv_val,term_eq,term_eq,hd,ht,
    abs_inv,Real.inv_rpow (abs_nonneg _),Int.cast_neg,neg_div,Real.rpow_neg (abs_nonneg _),
    sgn_eq (inv_ne_zero (a (g.π i)).ne_zero),sgn_eq (a (g.π i)).ne_zero]
  simp only [inv_pos]

theorem action (h : Carries g x y) : character y = (character x).comp (pull g) := by
  apply MonoidHom.ext
  intro a
  change (∏ i, term y i (a i).val) = ∏ i, term x i (pull g a i).val
  rw [← Equiv.prod_comp g.π]
  exact Finset.prod_congr rfl fun i _ ↦ (term_move h a i).symm

theorem carries_iff_pull : Carries g x y ↔ character y = (character x).comp (pull g) := by
  refine ⟨action, fun h ↦ ?_⟩
  have hy := faithful (h.trans (action (carries g x)).symm)
  rw [hy]
  exact carries g x

end BMSZ.Theory.SplitVogan
