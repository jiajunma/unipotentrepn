import CombUnipotent.Theory.GoodAbsoluteSpecified
import CombUnipotent.Analysis.IntegralTenSuccessive

/-! # The full open interval of weights at consecutive rows -/

noncomputable section

namespace BMSZ.Theory.GoodAbsolute
open Analysis
open Analysis.SectionTen.InductionStep
open Analysis.RootDensity Analysis.QuotientDual
open Analysis.Symplectic Analysis.Heisenberg
open Analysis.Positive Analysis.ActualMargins
open MeasureTheory
open scoped Classical

variable {S A : Stage} {x y : ℕ} {ys : List ℕ} {θ : ℝ} (d : Successor S A x)

/-- In the last row there is no second row and the radius vanishes.
The quantified test then permits every weight. -/
def Admissible (S A : Stage) (x : ℕ) (θ : ℝ) : Prop :=
  ∀ y ys, A.rows = y :: ys → θ < (x : ℝ) - y + S.sig.kind.delta

include d

theorem margin (h : A.rows = y :: ys) :
    first S.sig A.sig A.order = (x : ℝ) - y + S.sig.kind.delta := by
  have he := S.sig.kind.induction_margin ((x :: y :: ys).sum : ℕ) x y
  dsimp only at he
  have hh : A.sig.kind.dual = S.sig.kind := by
    rw [d.dual]
    cases S.sig.kind <;> rfl
  rw [first,Stage.order,h,hh,S.dimension,A.dimension,d.rows,h,d.dual]
  simp only [List.sum_cons,Nat.cast_add,add_sub_cancel_left] at he ⊢
  exact he

theorem last (h : A.rows = []) :
    A.sig.rank = 0 ∧ 0 < first S.sig A.sig A.order := by
  have h₁ := S.dimension
  have h₂ := A.dimension
  rw [d.rows,h] at h₁
  rw [h] at h₂
  obtain ⟨hr,_,ho,_⟩ := one_row d.dual d.pos (by simpa using h₁) (by simpa using h₂)
  have hx : 0 ≤ A.sig.kind.extra := by cases A.sig.kind <;> norm_num [Kind.extra]
  rw [first,Stage.order,h]
  exact ⟨hr,by linarith⟩

theorem below (hθ : θ < S.sig.kind.delta) : Admissible S A x θ := by
  intro y ys h
  have hr := S.sorted
  rw [d.rows,h,List.pairwise_cons] at hr
  have hy : (y : ℝ) ≤ x := by exact_mod_cast hr.1 _ List.mem_cons_self
  linarith

theorem strict : 0 < first S.sig A.sig A.order := by
  cases h : A.rows with
  | nil => exact (last d h).2
  | cons y ys =>
    rw [margin d h]
    exact below d (Kind.delta_pos _) y ys h

omit d in
theorem zero (hr : A.sig.rank = 0) (g : A.G) :
    radius A.toClassicalGroup g = 0 := by
  have he : IsEmpty (Fin A.sig.rank) := by rw [hr]; infer_instance
  simp [radius,mass]

end BMSZ.Theory.GoodAbsolute
