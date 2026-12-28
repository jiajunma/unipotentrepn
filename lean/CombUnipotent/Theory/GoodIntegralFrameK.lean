import CombUnipotent.Theory.GoodIntegralProduct

/-! # Constructing compact coordinates by the inverse function theorem -/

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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {B : Type} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
  {R : K →* B} {u : E → K}

theorem compact_from_matrix (h : Continuous R) (hu : Extension.Product {d | Direction d} u)
    (m : Extension.MatrixFrame R u) :
    ∃ C : CompactCoordinates K, Extension.Product {d | Direction d} C.u := by
  have hd : ∀ d : ℝ → K, Direction d → ContDiff ℝ ∞ (R ∘ d) :=
    fun _ e ↦ line_regular h e
  have hs := word_regular h hu
  obtain ⟨v,_,hv,he⟩ := m.retract h hu.continuous hu.zero hs
  have hit : Extension.smooth {d | Direction d} = Extension.ordinary u :=
    Extension.smooth_eq_ordinary hu m h (fun _ e ↦ e) hd
  let C : CompactCoordinates K :=
    ⟨E,B,R,u,v,h,hu.continuous,hs,hv,he,hd,hit⟩
  exact ⟨C,hu⟩

end Directional

end BMSZ.Theory.GoodIntegral
