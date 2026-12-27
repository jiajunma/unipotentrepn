import CombUnipotent.Theory.GoodDirectionsGenerators

/-! # Real Lie velocities suffice for all one-parameter subgroups -/

noncomputable section

namespace BMSZ.Theory.GoodDirections
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.Heisenberg
open Analysis (CompletedTensor Model pureTensor)
open scoped ContDiff
open _root_.ACResult _root_.ILS Orbit.MYD
open Analysis.OpenCell.Compact
open GoodDifferential
open Analysis.Polar.Lie NormedSpace
open scoped Matrix.Norms.Operator

variable {S : ClassicalGroup} (a : S.CoverData)
  {d : ℝ → S.G} (hd : ∀ s t, d (s+t) = d s * d t)
  {X : real S.space} (hx : HasDerivAt (S.native.represent ∘ d) (matrices S.space X.val) 0)

include hd hx in
theorem continuous :
    Continuous (S.native.represent ∘ d) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hf : ContinuousAt (S.native.represent ∘ d) (t-t) := by
    rw [sub_self]
    exact hx.continuousAt
  have hg : ContinuousAt (fun u : ℝ ↦ u - t) t := continuousAt_id.sub_const t
  have hh : ContinuousAt (fun u ↦ S.native.represent (d t) *
      S.native.represent (d (u-t))) t :=
    continuousAt_const.mul (hf.comp (f := fun u : ℝ ↦ u-t) hg)
  simpa only [Function.comp_def,← map_mul,← hd,add_sub_cancel] using! hh

include hd hx a in
theorem eq_axis : d = axis a X := by
  have h0 : d 0 = 1 := by
    apply mul_left_cancel (a := d 0)
    rw [← hd,zero_add,mul_one]
  obtain ⟨Y,hy⟩ := OneParam.exponential (S.native.represent ∘ d) (continuous hd hx)
    (by rw [Function.comp_apply,h0,map_one])
    (by intro x y; simp only [Function.comp_apply,hd,map_mul])
  have h : matrices S.space X.val = Y := by
    rw [funext hy] at hx
    exact hx.unique (exp_derivative (S := S) _)
  apply unique a hd (direction a X).add
  intro t
  rw [matrix,h]
  exact hy t

theorem exponentials (A : Stage) (a : A.toClassicalGroup.CoverData)
    (h : Full A.toClassicalGroup A.dirs) : Bar.Exponentials A := by
  intro d hd
  obtain ⟨X,hx,_⟩ := existsUnique_axis a d hd
  obtain ⟨r,hr⟩ := h X
  exact ⟨r,(eq_axis a (A.add r) hr).trans hx⟩

end BMSZ.Theory.GoodDirections
