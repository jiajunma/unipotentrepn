import CombUnipotent.Howe.ModerateNormalization
import CombUnipotent.Analysis.NativeRallisSourceSquare

/-!
# Bounds on matrix entries along a normalized net

Both ordinary Cauchy--Schwarz and an estimate with a fixed loss
constant turn a vanishing vector and a bounded vector into a
vanishing scalar.
-/

noncomputable section
namespace BMSZ.Howe.Moderate
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open Sobolev Filter Topology
open scoped Classical InnerProductSpace ComplexConjugate
open RallisRange.SourceNorms

variable {E : Type} [AddCommGroup E] [Module ℂ E] {p : Seminorm ℂ E}
  {Z : Type} {l : Filter Z} {x y : Z → E}

def Limited (p : Seminorm ℂ E) (l : Filter Z) (x : Z → E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in l, p (x z) ≤ C

def SmallAt (p : Seminorm ℂ E) (l : Filter Z) (x : Z → E) : Prop :=
  Tendsto (fun z ↦ p (x z)) l (𝓝 0)

theorem SmallAt.limited (h : SmallAt p l x) : Limited p l x :=
  ⟨1,one_pos.le,(show Tendsto _ _ _ from h).eventually (ge_mem_nhds one_pos)⟩

theorem SmallAt.neg (h : SmallAt p l x) : SmallAt p l (fun z ↦ -x z) := by
  simpa only [SmallAt,map_neg_eq_map] using h

theorem SmallAt.of_sq (h : Tendsto (fun z ↦ p (x z)^2) l (𝓝 0)) :
    SmallAt p l x := by
  simpa only [SmallAt,Real.sqrt_sq (apply_nonneg p _),Real.sqrt_zero] using h.sqrt

theorem SmallAt.mul_limited (h : SmallAt p l x) (hy : Limited p l y)
    {a : Z → ℝ} {C : ℝ} (hc : 0 ≤ C) (ha : ∀ z, |a z| ≤ C * p (x z) * p (y z)) :
    Tendsto a l (𝓝 0) := by
  obtain ⟨M,_,hm⟩ := hy
  have ht : Tendsto (fun z ↦ C * p (x z) * M) l (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using
      ((show Tendsto _ _ _ from h).const_mul C).mul_const M
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero,Real.norm_eq_abs]
  refine squeeze_zero' ?_ ?_ ht
  · exact Eventually.of_forall fun _ ↦ abs_nonneg _
  filter_upwards [hm] with z hz
  exact (ha z).trans (mul_le_mul_of_nonneg_left hz (mul_nonneg hc (apply_nonneg p _)))

variable {J : Form E} (hJ : ∀ x, J x x = ↑((p x)^2))

include hJ

theorem pair_symm (u v : E) : (J u v).re = (J v u).re := by
  have h (z : E) : Nonnegative (J z z) := by rw [hJ];exact ⟨sq_nonneg _,rfl⟩
  simpa only [Complex.conj_re] using congrArg Complex.re (Analysis.Positive.hermitian h v u)

theorem small_pair (hx : SmallAt p l x) (hy : Limited p l y) :
    Tendsto (fun z ↦ (J (x z) (y z)).re) l (𝓝 0) := by
  apply hx.mul_limited hy (C := 1) one_pos.le
  intro z
  rw [one_mul]
  exact (Complex.abs_re_le_norm _).trans (HasForm.bounded hJ _ _)

end BMSZ.Howe.Moderate
