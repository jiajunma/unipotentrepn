import CombUnipotent.Theory.SiegelHighestBracket

/-! # Casimir on a highest vector from its three local relations -/

noncomputable section

namespace BMSZ.Theory.SiegelHighest
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap
open SiegelGenerator
open SiegelGraph
open SiegelBlock
open SiegelLength
open SiegelWitt
open SiegelRotation
open GoodIntegral.Directional Filter Topology
open scoped ContDiff
open SiegelMinor
open SiegelTranslate

open scoped Matrix
open SiegelCasimir
variable {m n : ℕ} {b : Bool} {x : Fin n → ℕ} {i j : Fin m}

variable {Q : Form (Fin m) b}

variable {W : Type} [AddCommGroup W] [Module ℂ W] {A : Calculus Q W} {v : W}

/-- Relations needed on just the candidate highest vector. -/
structure Vector (A : Calculus Q W) (x : Fin n → ℕ) (v : W) : Prop where
  diagonal : ∀ i, A.D (Q.root i i) v = weight x i • v
  upper : ∀ i j, i < j → A.D (Q.root i j) v = 0
  lie : ∀ i j, i < j → A.D (Q.root i j) (A.D (Q.root j i) v) -
    A.D (Q.root j i) (A.D (Q.root i j) v) = A.D (comm (Q.root i j) (Q.root j i)) v

namespace Vector
variable (p : Paired Q) (h : Vector A x v)
include p h

theorem roots (i j : Fin m) :
    A.D (Q.root i j) (A.D (Q.root j i) v) = contribution b x i j • v := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · have he := h.lie i j hij
    rw [h.upper _ _ hij,map_zero,sub_zero,p.bracket _ _ hij,map_smul,map_sub,
      LinearMap.smul_apply,LinearMap.sub_apply,h.diagonal,h.diagonal,← sub_smul,
      smul_smul,mul_comm] at he
    rw [contribution,ite_eq_right hij.ne',zero_add]
    exact he
  · rw [h.diagonal,map_smul,h.diagonal,smul_smul,contribution,ite_eq_left rfl,
      sub_self,zero_mul,add_zero]
  rw [h.upper _ _ hji,map_zero,contribution,ite_eq_right hji.ne,above,ite_eq_right hji.not_gt,
    mul_zero,add_zero,zero_smul]

theorem eigen (hr : m = if b then 2*n else 2*n+1) :
    A.casimir v = (eigenvalue b x:ℂ) • v := by
  simp only [Calculus.casimir,Calculus.total,LinearMap.smul_apply,LinearMap.sum_apply,
    mul_apply_eq_comp,h.roots p,← Finset.sum_smul,scalar x hr]
  rw [smul_smul,inv_mul_cancel_left₀ (by norm_num : (2:ℂ) ≠ 0)]

end Vector

end BMSZ.Theory.SiegelHighest
