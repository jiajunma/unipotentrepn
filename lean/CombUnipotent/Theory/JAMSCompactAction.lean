import CombUnipotent.Theory.JAMSCompactCoefficient
import CombUnipotent.Theory.InducedUnitaryHilbert
import CombUnipotent.Analysis.OpenCellCompactOrbits
import CombUnipotent.Analysis.IntegralGradedAverages
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! # Unitarity when a compact group realizes all operators of a simple action -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.CompactRow

open MeasureTheory Analysis InducedUnitary UnitaryLift
open scoped InnerProductSpace

variable {G K : Type} [Group G] [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K] (X : Action G) (i : K →* G)

/-- The compact action need only induce all the operators. In particular a
noncompact scalar kernel of the original group is allowed. -/
theorem compact_image_unitary (hs : X.Simple) [PolynormableSpace ℂ X.V]
    [FirstCountableTopology X.V]
    (hc : @CompleteSpace X.V (IsTopologicalAddGroup.rightUniformSpace _))
    (ho : ∀ v, Continuous fun a ↦ X.act (i a) v)
    (hall : ∀ g, ∃ a, X.act g = X.act (i a)) : Unitarizable X := by
  let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  let : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  let : CompleteSpace X.V := hc
  have : SeparatingDual ℂ X.V := SectionTen.Moment.separating
  have : Nontrivial X.V := hs.1
  obtain ⟨v, hv⟩ := exists_ne (0 : X.V)
  obtain ⟨L, hL⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hv
  have hj : Continuous (fun p : X.V × K ↦ X.act (i p.2) p.1) :=
    OpenCell.Compact.jointly (σ := (operators X).comp i) ho
  obtain ⟨T, ht⟩ := coefficient_map_exists X i L (inverse_coefficient_continuous X i L hj)
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let μ := Measure.haar (G := K)
  let D : HilbertMap X := {
    E := Lp ℂ 2 μ
    embed := (ContinuousMap.toLp 2 μ ℂ).comp T
    invariant := by
      intro g x y
      obtain ⟨a, ha⟩ := hall g
      rw [ha]
      change ⟪ContinuousMap.toLp 2 μ ℂ (T (X.act (i a) x)),
        ContinuousMap.toLp 2 μ ℂ (T (X.act (i a) y))⟫_ℂ =
        ⟪ContinuousMap.toLp 2 μ ℂ (T x), ContinuousMap.toLp 2 μ ℂ (T y)⟫_ℂ
      rw [compact_l2_pair, compact_l2_pair]
      exact compact_translate_pair μ a (T x) (T y) _ _
        (fun k ↦ coefficient_translate X i L T ht a k x)
        (fun k ↦ coefficient_translate X i L T ht a k y) }
  apply D.unitarizable_of_simple hs (x := v)
  exact compact_l2_detect μ (T v) 1 ((coefficient_at_one X i L T ht v).symm ▸ hL)

end BMSZ.Theory.Paper.JAMS.CompactRow
