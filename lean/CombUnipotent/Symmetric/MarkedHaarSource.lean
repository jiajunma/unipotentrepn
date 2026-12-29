import CombUnipotent.Symmetric.MarkedCircleCover
import CombUnipotent.Symmetric.MarkedMatrixCompact
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Measure

/-! # Compact Haar measure and the inclusion of the coordinate subgroup -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open Module BMSZ.Counting BMSZ.Counting.Symmetric.Marked
open MeasureTheory TopologicalSpace

theorem right_of_left {K : Type} [CommGroup K] [MeasurableSpace K] (μ : Measure K)
    [μ.IsMulLeftInvariant] :
    μ.IsMulRightInvariant := by
  refine ⟨?_⟩
  intro k
  have h : (fun x : K => x * k) = (k * ·) := by
    funext x
    exact mul_comm x k
  rw [h]
  exact map_mul_left_eq_self μ k

theorem top_haar_probability {K : Type} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K] :
    IsProbabilityMeasure (Measure.haarMeasure (⊤ : PositiveCompacts K)) := by
  refine ⟨?_⟩
  simpa only [PositiveCompacts.coe_top] using
    (Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts K)))

theorem commutative_target {H G : Type} [CommGroup H] [Group G] (e : H ≃* G) :
    IsMulCommutative G := by
  exact (MulEquiv.isMulCommutative e).mp (inferInstance : IsMulCommutative H)

theorem topological_target {H G : Type} [CommGroup H] [Group G] [TopologicalSpace H]
    [TopologicalSpace G] (e : H ≃* G) (hf : Continuous e) (hi : Continuous e.symm)
    [IsTopologicalGroup H] :
    IsTopologicalGroup G := by
  let f : G ≃ₜ H :=
    { toEquiv := e.symm.toEquiv
      continuous_toFun := hi
      continuous_invFun := hf }
  exact Topology.IsInducing.isTopologicalGroup e.symm f.isInducing

theorem continuous_compact_map {H G : Type} [CommGroup H] [Group G] [TopologicalSpace H]
    [TopologicalSpace G] (e : H ≃* G) (hf : Continuous e) (L : Subgroup H) :
    Continuous (e.toMonoidHom.comp L.subtype) := by exact hf.comp continuous_subtypeVal

theorem compact_range {H G : Type} [CommGroup H] [Group G] (e : H ≃* G) (L : Subgroup H) :
    (e.toMonoidHom.comp L.subtype).range = L.map e.toMonoidHom := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, x.property, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

theorem injective_compact_map {H G : Type} [CommGroup H] [Group G] (e : H ≃* G) (L : Subgroup H) :
    Function.Injective (e.toMonoidHom.comp L.subtype) := by
  intro x y h
  apply Subtype.ext
  apply e.injective
  exact h

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep
