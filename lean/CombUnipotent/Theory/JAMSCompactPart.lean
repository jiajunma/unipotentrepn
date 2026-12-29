import CombUnipotent.Theory.JAMSDefinite

/-! # The full compact subgroup over the ordinary unitary matrices -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.PolarPath

open Matrix UnitaryFock UnitaryFock.Covariant UnitaryFock.Covariant.Signature CompactRow

/-- Retain the phase in the compact subgroup. The two points above
the identity on the determinant cover both belong to it. -/
def compactPart (g : GroupLabel) : Subgroup ((Sq g)ˣ × ℂˣ) :=
  group g ⊓ (MonoidHom.range (_root_.Unitary.toUnits : _root_.unitary (Sq g) →* (Sq g)ˣ)).prod
    (MonoidHom.range (_root_.Unitary.toUnits : _root_.unitary ℂ →* ℂˣ))

theorem compact_part_compact (g : GroupLabel) : CompactSpace ↥(compactPart g) := by
  apply isCompact_iff_compactSpace.mp
  exact ((ambient_compact (R := Sq g)).prod (ambient_compact (R := ℂ))).inter_left
    (signature_group_closed g)

def includeCompact (g : GroupLabel) : compactPart g →* group g :=
  Subgroup.inclusion inf_le_left

theorem include_continuous (g : GroupLabel) : Continuous (includeCompact g) :=
  continuous_subtype_val.subtype_mk _

theorem in_compact_part {g : GroupLabel} (x : group g)
    (h : (projection g x)ᴴ * projection g x = 1) :
    ∃ k : compactPart g, x = includeCompact g k := by
  have hm : x.val.1.val ∈ Matrix.unitaryGroup (Axis g) ℂ :=
    Matrix.mem_unitaryGroup_iff'.mpr h
  exact ⟨⟨x.val, x.property, in_unitary_range _ hm,
    in_unitary_range _ (phase_unitary (g := g) hm x.property.2)⟩, rfl⟩

end BMSZ.Theory.Paper.JAMS.PolarPath
