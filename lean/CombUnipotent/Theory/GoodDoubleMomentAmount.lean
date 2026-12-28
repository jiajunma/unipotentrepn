import CombUnipotent.Theory.GoodDoubleMomentBudget

/-! # A common positive radius at every large step -/

noncomputable section

namespace BMSZ.Theory.GoodDoubleMoment
open Analysis
open Analysis.SectionTen.InductionStep
open Analysis.RootDensity Analysis.QuotientDual
open Analysis.Symplectic Analysis.Heisenberg
open Analysis.Positive Analysis.ActualMargins
open MeasureTheory
open scoped Classical

open Analysis.SectionTen
variable {S A : Stage} {x : ℕ} (d : Successor S A x)

include d

theorem amount (hn : 2 ≤ S.sig.dim) :
    2 ≤ A.order + S.sig.kind.p₀ S.sig.dim A.sig.dim + 1 := by
  cases h : A.rows with
  | nil =>
    have hS : (2 : ℝ) ≤ S.sig.dim := by exact_mod_cast hn
    have hA := A.dimension
    rw [h,d.dual] at hA
    simp only [List.sum_nil,Nat.cast_zero,zero_add] at hA
    rw [Stage.order,h,hA]
    cases S.sig.kind <;> norm_num [Kind.p₀,Kind.dual,Kind.shift] <;> linarith
  | cons y ys =>
    have hm := GoodAbsolute.margin d h
    have ht := S.sorted
    rw [d.rows,h,List.pairwise_cons] at ht
    have hy : (y : ℝ) ≤ x := by exact_mod_cast ht.1 _ List.mem_cons_self
    have he := S.sig.kind.hypothesis_10_1 S.sig.dim A.sig.dim
    have hb : 2 + (if S.sig.kind = .Cstar then (2 : ℝ) else 0) ≤ S.sig.kind.delta := by
      cases S.sig.kind <;> norm_num [Kind.delta,Kind.mult]
    rw [first,d.dual] at hm
    linarith

theorem half_budget {κ : ℕ} (hn : 2 ≤ S.sig.dim)
    (hk : S.sig.kind.p₀ S.sig.dim A.sig.dim = (κ : ℝ)) :
    Budget κ A.order (1/2) (1/2) := by
  have h := amount d hn
  rw [hk] at h
  exact ⟨by norm_num,by norm_num,by norm_num,by linarith⟩

end BMSZ.Theory.GoodDoubleMoment
