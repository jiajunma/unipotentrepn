import CombUnipotent.Theory.GoodIntegralSliceSection

/-! # Existence of a smooth slice for a prescribed stabilizer -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open ContDiff Filter Topology BoundedContinuousFunction
open scoped Classical ComplexConjugate

namespace Slice

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  {B : G →* (D →L[ℝ] D)} {S : Subgroup G} {V : Submodule ℝ (D →L[ℝ] D)}
  {T : Submodule ℝ (D →L[ℝ] D)}

theorem Model.section_exists (m : Model B V) (n : Model (B.comp S.subtype) T) (h : T ≤ V) :
    ∃ d, Nonempty (Section B S (Coordinates d)) := by
  obtain ⟨d,e,he⟩ := complement h
  obtain ⟨p⟩ := m.factorization n e he
  exact ⟨d,p.section_exists m.proper.continuous⟩

theorem Model.affine_section (m : Model B V) {P : Submodule ℝ (D →L[ℝ] D)}
    (h : Affine B S P) : ∃ d, Nonempty (Section B S (Coordinates d)) :=
  m.section_exists (m.subgroup h) inf_le_left

end Slice

end BMSZ.Theory.GoodIntegral.Directional
