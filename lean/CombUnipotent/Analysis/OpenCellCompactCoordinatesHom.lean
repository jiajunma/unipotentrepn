import CombUnipotent.Analysis.OpenCellCompactCoordinatesDouble

/-! # Continuity on the source by product coordinates -/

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

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {u : N → G}
  {P : Set (ℝ → G)}

include hc hk ha in
omit [IsTopologicalGroup G] in
theorem product (hu : Extension.Product P u) : Continuous (a ∘ u) := by
  induction hu with
  | unit => exact continuous_const
  | @step u hu d hd _ l ih =>
    simp only [Function.comp_def,map_mul]
    exact ih.mul ((map_cont hc hk ha hd).comp l.continuous)

include hc hk ha in
theorem hom [CompleteSpace N] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : G → E} (hb : Continuous B)
    (hu : Extension.Product P u) (h : Extension.MatrixFrame B u) :
    Continuous a := by
  obtain ⟨v,_,hv,he,_⟩ := h.inverse hb.continuousAt hu.continuous.continuousAt hu.zero
  apply continuous_of_continuousAt_one
  apply (((product hc hk ha hu).continuousAt).comp hv).congr
  filter_upwards [he] with x hx
  simp [hx]

end Direction

end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
