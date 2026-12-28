import CombUnipotent.Theory.GoodIntegralCoordinatesK

/-! # Ordered exponential parameters and the multiplication chart -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

namespace Directional

open ContDiff

variable {K : Type} [TopologicalSpace K] [Group K] [IsTopologicalGroup K]

variable {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
  {R : G →* B} {u : E → G}

omit [IsTopologicalGroup G] in
theorem line_regular (h : Continuous R) {d : ℝ → G} (hd : Direction d) :
    ContDiff ℝ ∞ (R ∘ d) := by
  obtain ⟨A,hA⟩ := OneParam.exponential (R ∘ d) (h.comp hd.cont)
    (by rw [Function.comp_apply,hd.zero,map_one])
    (fun r t ↦ by rw [Function.comp_apply,hd.add,map_mul]; rfl)
  rw [show R ∘ d = NormedSpace.exp ∘ ContinuousLinearMap.toSpanSingleton ℝ A from funext hA]
  have a : ContDiff ℝ ∞ (NormedSpace.exp (𝔸 := B)) :=
    (show AnalyticOnNhd ℝ NormedSpace.exp Set.univ from fun _ _ ↦
      NormedSpace.exp_analytic _).contDiff
  exact a.comp (ContinuousLinearMap.toSpanSingleton ℝ A).contDiff

omit [IsTopologicalGroup G] in
theorem word_regular (h : Continuous R) (hw : Extension.Product {d | Direction d} u) :
    ContDiff ℝ ∞ (R ∘ u) :=
  (hw.matrix (R := R) (fun _ hd ↦ line_regular h hd)).1

/-- Full-rank multiplication of a parabolic word by a compact word.
The parabolic and compact parameters need not be disjoint. -/
structure Multiplication (P : Subgroup G) (i : K →* G) where
  V : Type
  [add : NormedAddCommGroup V]
  [moduleV : NormedSpace ℝ V]
  [completeV : CompleteSpace V]
  B : Type
  [ring : NormedRing B]
  [algebra : NormedAlgebra ℝ B]
  [completeB : CompleteSpace B]
  T : G →* B
  cont : Continuous T
  p : V → P
  k : V → K
  parabolic : Extension.Product {d | Direction d} p
  compact : Extension.Product {d | Direction d} k
  frame : Extension.MatrixFrame T (fun z ↦ (p z).val * i (k z))

attribute [instance] Multiplication.add Multiplication.moduleV Multiplication.completeV
  Multiplication.ring Multiplication.algebra Multiplication.completeB

end Directional

end BMSZ.Theory.GoodIntegral
