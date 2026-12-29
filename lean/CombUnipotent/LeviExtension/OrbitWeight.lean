import CombUnipotent.Analysis.IntegralCycle
import CombUnipotent.AC.Second

/-! # Strictly positive weights on the difference of weak cycles -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen BMSZ.Orbit BMSZ.Orbit.SYD
open scoped Classical

variable {W : Type} [CommRing W] [LinearOrder W] [IsStrictOrderedRing W]
variable (w : SYD.Point → W) {x y : SYD.Cycle}

/-- Test a weak cycle by one weight for each signed orbit. -/
def orbit_weight : SYD.Cycle →ₗ[ℤ] W :=
  Finsupp.lsum ℤ fun a ↦ LinearMap.toSpanSingleton ℤ W (w a)

omit [LinearOrder W] [IsStrictOrderedRing W] in
theorem weight_value (x : SYD.Cycle) :
    orbit_weight w x = ∑ a ∈ x.support, x a • w a := by
  rfl

theorem unit_weight : orbit_weight (fun _ ↦ 1) = IntegralCycle.degree := by
  have e : (LinearMap.toSpanSingleton ℤ ℤ 1) = LinearMap.id := by ext; simp
  simp only [orbit_weight, e, IntegralCycle.degree]

/-- Only the support of the positive difference needs strictly
positive weights. The cycles being compared may be virtual. -/
theorem weight_detects (h : 0 ≤ x) (hn : x ≠ 0)
    (hw : ∀ a ∈ x.support, 0 < w a) : 0 < orbit_weight w x := by
  rw [weight_value]
  refine Finset.sum_pos (fun a ha ↦ ?_) (Finsupp.support_nonempty_iff.mpr hn)
  have hx : 0 < x a := lt_of_le_of_ne (h a) (Finsupp.mem_support_iff.mp ha).symm
  rw [zsmul_eq_mul]
  exact mul_pos (Int.cast_pos.mpr hx) (hw a ha)

theorem weight_strict (hw : ∀ a, 0 < w a) : StrictMono (orbit_weight w) := by
  intro x y h
  have e := weight_detects w (sub_nonneg.mpr h.le) (sub_ne_zero.mpr h.ne') (fun a _ ↦ hw a)
  rwa [map_sub,sub_pos] at e

/-- One reverse scalar inequality upgrades an upper bound to a
coefficientwise equality. The test can be chosen after the bound. -/
theorem positive_total (hw : ∀ a ∈ (y - x).support, 0 < w a)
    (h : x ≤ y) (b : orbit_weight w y ≤ orbit_weight w x) : x = y := by
  by_contra hn
  have e := weight_detects w (sub_nonneg.mpr h) (sub_ne_zero.mpr (Ne.symm hn)) hw
  rw [map_sub,sub_pos] at e
  exact b.not_gt e

theorem degree_total (h : x ≤ y) (b : IntegralCycle.degree y ≤ IntegralCycle.degree x) :
    x = y :=
  positive_total (fun _ ↦ (1 : ℤ)) (fun _ _ ↦ one_pos) h (by rwa [unit_weight])

end BMSZ.Theory.LeviExtension
