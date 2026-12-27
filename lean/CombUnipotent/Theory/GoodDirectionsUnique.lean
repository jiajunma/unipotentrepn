import CombUnipotent.Theory.GoodDirectionsTangent

/-! # Uniqueness of one-parameter groups on both linear and metaplectic models -/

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

include a in
theorem involution {z : S.G} (h : S.native.cover.proj z = 1) : z * z = 1 := by
  by_cases e : z = 1
  · rw [e,one_mul]
  exact inv_eq_iff_mul_eq_one.mp (a.other (by rw [map_inv,h,inv_one]) h
    (mt inv_eq_one.mp e) e)

include a in
theorem square {x y : S.G} (h : S.native.represent x = S.native.represent y) :
    x * x = y * y := by
  have e : S.native.cover.proj x = S.native.cover.proj y := mat_injective S.matrix h
  have hk : S.native.cover.proj (x * y⁻¹) = 1 := by rw [map_mul,map_inv,e,mul_inv_cancel]
  have hc := (mul_inv_eq_iff_eq_mul.mp (a.central hk y))
  calc
    x * x = ((x * y⁻¹) * y) * ((x * y⁻¹) * y) := by simp
    _ = (x * y⁻¹) * (y * (x * y⁻¹)) * y := by simp only [mul_assoc]
    _ = y * y := by rw [hc,← mul_assoc,involution a hk,one_mul]

include a in
theorem unique {d e : ℝ → S.G}
    (hd : ∀ u v, d (u+v) = d u * d v) (he : ∀ u v, e (u+v) = e u * e v)
    (h : ∀ t, S.native.represent (d t) = S.native.represent (e t)) : d = e := by
  funext t
  rw [← add_halves t,hd,he]
  exact square a (h _)

end BMSZ.Theory.GoodDirections
