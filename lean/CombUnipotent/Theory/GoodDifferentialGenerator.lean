import CombUnipotent.Theory.GoodPrimitiveApplication

/-! # Continuity of the infinitesimal oscillator operators -/

noncomputable section

namespace BMSZ.Theory.GoodDifferential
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

variable {S : Stage} {U : Type} [AddCommGroup U] [Module ℂ U] [UniformSpace U]
  [IsUniformAddGroup U] [PolynormableSpace ℂ U] [FirstCountableTopology U]
  [CompleteSpace U] [T2Space U] {t : S.G →* (U →L[ℂ] U)}
  {w : S.R →ₐ[ℂ] Module.End ℂ U} (e : InductionStep.Compatible S.dirs t w)

include e

omit [PolynormableSpace ℂ U] [CompleteSpace U] [FirstCountableTopology U] [T2Space U] in
theorem translated (a : S.dirs.generators) (y : U) (L : U →L[ℂ] ℂ) (r : ℝ) :
    HasDerivAt (fun u ↦ L (t (S.dirs.curve a u) y))
      (L (t (S.dirs.curve a r) (w a y))) r := by
  have h := e a y (L.comp (t (S.dirs.curve a r)))
  rw [← sub_self r] at h
  have q := h.comp_sub_const r r
  have f (x : ℝ) : t (S.dirs.curve a r) (t (S.dirs.curve a (x-r)) y) =
      t (S.dirs.curve a x) y := by
    change (t (S.dirs.curve a r) * t (S.dirs.curve a (x-r))) y = _
    rw [← map_mul,← S.add,show r + (x-r) = x by ring]
  simpa only [ContinuousLinearMap.comp_apply,f] using q

omit [PolynormableSpace ℂ U] [CompleteSpace U] [FirstCountableTopology U] [T2Space U] in
theorem smooth (a : S.dirs.generators) :
    Analysis.OpenCell.Closure.Smooth (fun u ↦ t (S.dirs.curve a u)) := by
  intro y L
  apply contDiff_infty.mpr
  intro n
  induction n generalizing y with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun r ↦ (translated e a y L r).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun r ↦ (translated e a y L r).differentiableAt,by simp,?_⟩
    rw [funext fun r ↦ (translated e a y L r).deriv]
    exact ih _

theorem generator (a : S.dirs.generators) : Continuous (w a) := by
  obtain ⟨A,_,ha⟩ := (smooth e a).differential
  have : SeparatingDual ℂ U := Moment.separating
  have f : ⇑(w a) = ⇑(A 0) := by
    funext y
    exact (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
      fun L ↦ (e a y L).unique (ha 0 y L)
  rw [f]
  exact (A 0).continuous

theorem continuous (a : S.R) : Continuous (w a) := by
  have ha : a ∈ Algebra.adjoin ℂ S.dirs.generators := by rw [S.dirs.span]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem a h => exact generator e ⟨a,h⟩
  | algebraMap c =>
    rw [w.commutes]
    exact continuous_const.smul continuous_id
  | add a b _ _ h k => rw [map_add]; exact h.add k
  | mul a b _ _ h k => rw [map_mul]; exact h.comp k

end BMSZ.Theory.GoodDifferential
