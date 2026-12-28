import CombUnipotent.Theory.InducedUnitaryModulus
import CombUnipotent.Theory.MixedParameterLinearTopology

/-! # Triviality of the ambient modular character on central and compact elements -/

noncomputable section
namespace BMSZ.Theory.MixedParameter.Segment
open MeasureTheory Matrix
open GoodUnitary (Slots)
open scoped Classical Matrix NNReal

namespace Reduction
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]

theorem center_one (x : G) (h : ∀ g, g*x = x*g) : Measure.modularCharacter x = 1 := by
  let : MeasurableSpace G := borel _
  let : BorelSpace G := ⟨rfl⟩
  symm
  apply InducedUnitary.scalar_unique Measure.haar x
  rw [funext h,map_mul_left_eq_self,one_smul]

omit [SecondCountableTopology G] [T2Space G] in
theorem compact_one (K : Subgroup G) [CompactSpace K] (k : K) :
    Measure.modularCharacter k.val = 1 := by
  let : MeasurableSpace G := borel _
  let : BorelSpace G := ⟨rfl⟩
  let φ := Measure.modularCharacter (G := G)
  have h : Continuous fun a : K ↦ (φ a.val : ℝ) :=
    (Analysis.Positive.ANCoordinates.modular_continuous (Measure.haar (G := G))).comp
      continuous_subtypeVal
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty h.continuousOn
  have b (y : K) : φ y.val ≤ 1 := by
    have e' := hx (Set.mem_univ (y*x))
    have e : φ (y.val*x.val) ≤ φ x.val := NNReal.coe_le_coe.mp e'
    rw [map_mul] at e
    exact le_of_mul_le_mul_right (e.trans_eq (one_mul _).symm)
      (Measure.modularCharacterFun_pos x.val)
  apply le_antisymm (b k)
  calc
    1 = φ (k⁻¹ : K).val * φ k.val := by rw [← map_mul, Subgroup.coe_inv,inv_mul_cancel,map_one]
    _ ≤ 1 * φ k.val := mul_le_mul_of_nonneg_right (b k⁻¹) zero_le
    _ = _ := one_mul _

end Reduction
end BMSZ.Theory.MixedParameter.Segment
