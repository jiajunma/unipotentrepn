import CombUnipotent.Theory.SplitVoganWeyl

/-! # Recovering the ordered parameters from the continuous split character -/

noncomputable section

namespace BMSZ.Theory.SplitVogan
open Analysis (Kind)
open Counting Counting.BlockSigns
open scoped Classical

open GLPrincipal (term term_eq term_mul sgn sgn_eq)
variable {s : Kind} {n : ℕ} {x y : Param (Fin n)}

def character (x : Param (Fin n)) : Character n where
  toFun a := ∏ i, term x i (a i).val
  map_one' := by simp [term,sgn]
  map_mul' a b := by simp only [Pi.mul_apply,Units.val_mul,term_mul,Finset.prod_mul_distrib]

theorem continuous (x : Param (Fin n)) : Continuous (character x) := by
  refine continuous_finsetProd (f := fun (i : Fin n) (a : Torus n) ↦
    term x i (a i).val) Finset.univ ?_
  intro i _
  simp_rw [term_eq]
  have hc := Units.continuous_val.comp (continuous_apply (A := fun _ : Fin n ↦ ℝˣ) i)
  have hn (a : Torus n) : |(a i).val| ≠ 0 := abs_ne_zero.mpr (a i).ne_zero
  refine Continuous.mul ?_ (Complex.continuous_ofReal.comp
    (hc.abs.rpow_const fun a ↦ Or.inl (hn a)))
  by_cases h : x.δ i
  · simp only [h,ite_true]
    exact Complex.continuous_ofReal.comp (hc.div₀ hc.abs hn)
  · simp only [h]
    exact continuous_const

theorem entry (x : Param (Fin n)) (i : Fin n) (a : ℝˣ) :
    character x (Pi.mulSingle i a) = term x i a.val := by
  simp only [character,MonoidHom.coe_mk,OneHom.coe_mk]
  rw [Finset.prod_eq_single i]
  · rw [Pi.mulSingle_eq_same]
  · intro j _ h
    rw [Pi.mulSingle_eq_of_ne h]
    simp [term,sgn]
  simp

theorem bit (x : Param (Fin n)) (i : Fin n) :
    character x (Pi.mulSingle i (-1)) = if x.δ i then -1 else 1 := by
  rw [entry]
  simp [term,sgn]

def scale : ℝˣ := Units.mk0 (Real.exp 2) (Real.exp_pos _).ne'

theorem exponent (x : Param (Fin n)) (i : Fin n) :
    character x (Pi.mulSingle i scale) = (Real.exp (x.twice i) : ℂ) := by
  rw [entry,term_eq]
  change (if x.δ i then sgn (Real.exp 2) else 1) *
    ((|Real.exp 2| ^ ((x.twice i : ℝ) / 2) : ℝ) : ℂ) = _
  rw [sgn_eq (Real.exp_pos _).ne',ite_eq_left (Real.exp_pos _),ite_self,one_mul,
    abs_of_pos (Real.exp_pos _),Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,
    mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

theorem faithful : Function.Injective (character (n := n)) := by
  intro x y h
  have he : x.δ = y.δ := by
    funext i
    have hu := DFunLike.congr_fun h (Pi.mulSingle i (-1))
    rw [bit,bit] at hu
    cases hx : x.δ i <;> cases hy : y.δ i <;> first | rfl | norm_num [hx,hy] at hu
  have ht : x.twice = y.twice := by
    funext i
    have hu := DFunLike.congr_fun h (Pi.mulSingle i scale)
    rw [exponent,exponent,Complex.ofReal_inj,Real.exp_eq_exp,Int.cast_inj] at hu
    exact hu
  cases x
  cases y
  congr

end BMSZ.Theory.SplitVogan
