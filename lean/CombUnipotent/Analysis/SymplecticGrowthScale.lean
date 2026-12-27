import CombUnipotent.Analysis.SymplecticGrowthDilation
import CombUnipotent.Analysis.SymplecticGeneral
import CombUnipotent.Analysis.SchwartzComplete
import CombUnipotent.Analysis.OpenCellGeometryOpen

/-! # Dilation and compact rotation estimates for arbitrary continuous seminorms -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open MeasureTheory Heisenberg RootDensity QuotientDual Topology

namespace RadialGrowth
open scoped NNReal


open Real Finset
variable {l : ℕ}

theorem scale_control (p : Seminorm ℂ (Model l)) (hp : Continuous p) :
    ∃ (k : ℕ) (q : Seminorm ℂ (Model l)), Continuous q ∧
      ∀ (w : Coord l), (∀ i, 0 ≤ w i) → ∀ x, p (scale w x) ≤ exp (∑ i, w i) ^ k * q x := by
  let r := schwartzSeminormFamily ℂ (Coord l) ℂ
  obtain ⟨s,C,_,hs⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℂ (Coord l) ℂ) p hp
  have hc : Continuous ⇑(s.sup r) :=
    Seminorm.continuous_finsetSup fun i _ ↦ SchwartzMap.continuous_seminorm i.1 i.2
  refine ⟨s.sup Prod.fst,C • s.sup r,continuous_const.mul hc,fun w h x ↦ ?_⟩
  let R := exp (∑ i, w i)
  have hr : 1 ≤ R := one_le_exp_iff.mpr (sum_nonneg fun i _ ↦ h i)
  have ha := hs (scale w x)
  change p _ ≤ (C:ℝ) * s.sup r (scale w x) at ha
  refine ha.trans ?_
  change (C:ℝ) * s.sup r _ ≤ R ^ _ * ((C:ℝ) * s.sup r x)
  rw [mul_left_comm (R ^ _)]
  apply mul_le_mul_of_nonneg_left _ C.2
  apply Seminorm.finset_sup_apply_le (mul_nonneg (by positivity) (apply_nonneg _ _))
  intro i hi
  refine (scale_bound h i.1 i.2 x).trans ?_
  exact mul_le_mul (pow_le_pow_right₀ hr (Finset.le_sup (f := Prod.fst) hi))
    ((Finset.le_sup (f := r) hi) x) (apply_nonneg _ _) (by positivity)

theorem compact_control (p : Seminorm ℂ (Model l)) (hp : Continuous p) :
    ∃ q : Seminorm ℂ (Model l), Continuous q ∧ ∀ k x,
      p (((CompactFrame.oscillator l).atPoint k).op x) ≤ q x := by
  have := OpenCell.frechet_baire (Model l)
  let O := CompactFrame.oscillator l
  let r := fun k ↦ p.comp (O.atPoint k).op.toContinuousLinearMap.toLinearMap
  have hb : BddAbove (Set.range r) := by
    rw [Seminorm.bddAbove_range_iff]
    exact fun x ↦ (isCompact_range (hp.comp (O.strong x))).bddAbove
  refine ⟨⨆ k, r k,?_,fun k x ↦ (le_ciSup hb k) x⟩
  rw [Seminorm.coe_iSup_eq hb]
  exact Seminorm.continuous_iSup r (fun k ↦ hp.comp (O.atPoint k).op.continuous) hb

end RadialGrowth
end BMSZ.Analysis.Symplectic
