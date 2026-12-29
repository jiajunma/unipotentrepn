import CombUnipotent.Analysis.NativeRallisReductiveDual
import CombUnipotent.Analysis.NativeRallisReductiveVariation
import CombUnipotent.Howe.TraceStationary

/-! # The minimum of a nilpotent orbit closure -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Reductive
open LinearMap Metric NormedSpace
open scoped Classical RealInnerProductSpace

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ} (c : Frame V n)

namespace Frame

def hs : c.lie →ₗ[ℝ] c.lie →ₗ[ℝ] ℝ := (realTrace c.lie).comp c.flip

theorem hs_axis (i : Fin n) (X : c.lie) : c.hs (c.a i) X = c.a.repr X i :=
  c.dual_apply i X

theorem hs_pos {X : c.lie} (hne : X ≠ 0) : 0 < c.hs X X :=
  orthogonal_positive c.a _ c.hs_axis hne

theorem hs_symm (X Y : c.lie) : c.hs X Y = c.hs Y X := by
  have h : c.hs = c.hs.flip := by
    apply c.a.ext
    intro i
    apply c.a.ext
    intro j
    change c.hs (c.a i) (c.a j) = c.hs (c.a j) (c.a i)
    simp [hs_axis,Finsupp.single_apply,eq_comm]
  exact DFunLike.congr_fun (DFunLike.congr_fun h X) Y

@[instance_reducible] def realCore : InnerProductSpace.Core ℝ c.lie where
  inner X Y := c.hs X Y
  conj_inner_symm X Y := c.hs_symm _ _
  re_inner_nonneg X := by
    by_cases e : X = 0
    · simp [e]
    exact (c.hs_pos e).le
  add_left X Y Z := by simp
  smul_left X Y r := by simp
  definite X hx := by
    exact by_contra fun h ↦ (c.hs_pos h).ne' hx

theorem hs_bracket (X H : c.lie) :
    c.hs X (c.bracketReal H X) =
      c.hs (c.flip H) (c.bracketReal X (c.flip X)) := by
  change realTrace c.lie (c.flip X) _ = realTrace c.lie (c.flip (c.flip H)) _
  rw [flip_sq]
  exact congrArg Complex.re (trace_variation X.val (c.flip X).val H.val)

end Frame

theorem stationary_zero (X : c.lie) (hn : IsNilpotent X.val)
    (h : ∀ H, c.hs X (c.bracketReal H X) = 0) : X = 0 := by
  let B := c.bracketReal X (c.flip X)
  have hb := h (c.flip B)
  rw [c.hs_bracket,c.flip_sq] at hb
  have hz : B = 0 := by_contra fun he ↦ (c.hs_pos he).ne' hb
  have hc : Commute X.val (c.flip X).val :=
    sub_eq_zero.mp (show B.val = 0 from congrArg Subtype.val hz)
  have ht := nil_commuting_trace hn hc
  by_contra hn'
  have hp := c.hs_pos hn'
  change 0 < (trace ℂ V ((c.flip X).val * X.val)).re at hp
  rw [ht,Complex.zero_re] at hp
  exact lt_irrefl _ hp

end BMSZ.Analysis.OpenCell.Reductive
