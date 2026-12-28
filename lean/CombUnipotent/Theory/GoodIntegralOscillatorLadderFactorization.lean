import CombUnipotent.Theory.GoodIntegralOscillatorLadderAxis
import CombUnipotent.Theory.GoodIntegralOscillatorLadderFlow

/-! # A real Cartan factorization supplies the simultaneous positivity test -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


namespace Ladder
open Real Finset Module
open Complex (I)
open Moment.Fock
open scoped SchwartzMap
variable {n : ℕ}

variable {B : Frame n} {t : Fin n → ℝ} {N : Submodule ℂ (Model n)}

theorem Flow.top (F : Flow N B t) (hN : IsClosed (N : Set (Model n))) {m : ℕ}
    {u : Model n} (hu : u ∈ grade n m) : quadratic B t up u ∈ smaller N (m+1+1) := by
  have hs : grade n m ≤ smaller N (m+1+1) :=
    le_trans (grade_le (by omega)) le_sup_right
  have hl : quadratic B t down u ∈ smaller N (m+1+1) := by
    match m with
    | 0 => simp [quadratic_apply,down_zero hu]
    | 1 => simp [quadratic_apply,fun v ↦ down_zero (down_mem hu v)]
    | m+1+1 =>
      exact (show grade n m ≤ smaller N (m+1+1+1+1) from
        le_trans (grade_le (by omega)) le_sup_right) (quadratic_down B t hu)
  rw [relation]
  refine Submodule.sub_mem _ (Submodule.sub_mem _ hl ?_) (Submodule.smul_mem _ _ (hs hu))
  exact (show N ≤ smaller N (m+1+1) from le_sup_left) (Submodule.smul_mem N _ (F.vanishes hN u))

variable {P L R : Coord n ≃L[ℝ] Coord n} {T A K H : Implementer n}

def Axis.factors (axis : Axis B t P) (a : Pullback A P) (l : Pullback K L) (r : Pullback H R)
    (ol : ∀ v w, dot (L v) (L w) = dot v w) (or : ∀ v w, dot (R v) (R w) = dot v w)
    (cl : ∀ u, K.op u - u ∈ N) (cr : ∀ u, H.op u - u ∈ N)
    (hN : IsClosed (N : Set (Model n))) (F : Flow N B (fun i ↦ tanh (t i)))
    (h : ∀ u, T.op u = K.op (A.op (H.op u))) : Factors N T where
  l := K
  a := A
  r := H
  left := l.rotates ol cl
  right := r.rotates or cr
  product := h
  step := axis.step a
  relation _ _ hu := F.top hN hu

end Ladder
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
