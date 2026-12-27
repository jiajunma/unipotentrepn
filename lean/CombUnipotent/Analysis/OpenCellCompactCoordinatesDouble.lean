import CombUnipotent.Analysis.OpenCellCompactCoordinatesImage

/-! # Continuity of homomorphisms into double covers detected in defining coordinates -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open Symplectic.Two
open OpenCell Compact Diagonal.Forms

variable {S A U R : ClassicalGroup} {l m n : ℕ}
open Filter
namespace Direction
variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H] [T2Space H]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {T : H →* (V →L[ℝ] V)} {a : G →* H}
  (hc : IsClosedMap T) (hk : ∃ z, ∀ x, T x = 1 → x = 1 ∨ x = z)
  (ha : Continuous (T ∘ a))

include hk in
omit [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] in
theorem squares {x y : H} (hxy : T x = T y) : x*x = y*y := by
  by_cases h : x = y
  · rw [h]
  obtain ⟨z,hz⟩ := hk
  have hl : y*x⁻¹ = z := (hz _ (by rw [map_mul,← hxy,← map_mul,mul_inv_cancel,map_one]))
    |>.resolve_left (fun he ↦ h (mul_inv_eq_one.mp he).symm)
  have hr : y⁻¹*x = z := (hz _ (by rw [map_mul,hxy,← map_mul,inv_mul_cancel,map_one]))
    |>.resolve_left (fun he ↦ h (inv_mul_eq_one.mp he).symm)
  calc
    _ = (y*(y⁻¹*x))*x := by rw [mul_inv_cancel_left]
    _ = _ := by rw [hr,← hl,mul_assoc,inv_mul_cancel_right]

include hc hk ha in
omit [IsTopologicalGroup G] in
theorem map_cont {d : ℝ → G} (hd : OpenCell.Compact.Direction d) : Continuous (a ∘ d) := by
  let f := T ∘ a ∘ d
  have hm (s t) : f (s+t) = f s * f t := by simp only [f,Function.comp_apply,hd.add,map_mul]
  have hf : {h | T h = 1}.Finite := by
    obtain ⟨z,hz⟩ := hk
    exact ((Set.finite_singleton z).insert 1).subset (fun x hx ↦ hz x hx)
  obtain ⟨u,hu,he⟩ := OneParam.lift T hc hf f (ha.comp hd.cont).continuousAt
    (by simp [f,hd.zero]) hm (Eventually.of_forall (fun t ↦ Set.mem_range_self _))
  refine hu.cont.congr (fun t ↦ ?_)
  have hl : T (u (t/2)) = T (a (d (t/2))) := congrFun he _
  rw [← add_halves t,hu.add,Function.comp_apply,hd.add,map_mul]
  exact squares hk hl

end Direction

end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
