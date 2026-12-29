import CombUnipotent.Howe.GradeModel
import CombUnipotent.Howe.Commuting

/-!
# A finite compact complement to the discarded degrees

Choose one complement using the product compact group. Its retraction
then intertwines each separate action by uniqueness of the decomposition.
-/

noncomputable section
namespace BMSZ.Howe
open MeasureTheory Module

variable {K M : Type*} [Group K] [AddCommGroup M] [Module ℂ M]

structure Lowest (D Z : Submodule ℂ M) where
  space : Submodule ℂ M
  inside : space ≤ D
  disjoint : ∀ x ∈ space, x ∈ Z → x = 0
  proj : D →ₗ[ℂ] space
  diff : ∀ x, x.val - (proj x).val ∈ Z

namespace Lowest

variable {D Z : Submodule ℂ M} (J : Lowest D Z)

def incl : J.space →ₗ[ℂ] D := Submodule.inclusion J.inside

theorem fixed (v : J.space) : J.proj (J.incl v) = v := by
  apply Subtype.ext
  exact (sub_eq_zero.mp (J.disjoint _
    (J.space.sub_mem v.prop (J.proj (J.incl v)).prop) (J.diff (J.incl v)))).symm

theorem covers : D ≤ Z ⊔ J.space := by
  intro x hx
  let v : D := ⟨x, hx⟩
  exact Submodule.mem_sup.mpr
    ⟨_, J.diff v, _, (J.proj v).prop, sub_add_cancel _ _⟩

section Actions

variable [TopologicalSpace M] [IsTopologicalAddGroup M] {π : K →* (M →L[ℂ] M)}
  (h : InvariantUnder π D) (hz : InvariantUnder π Z) (j : InvariantUnder π J.space)

theorem incl_maps : j.Maps h J.incl := fun _ _ ↦ rfl

include hz in
theorem proj_maps : h.Maps j J.proj := by
  intro k x
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply J.disjoint _ (J.space.sub_mem (J.proj (h.act k x)).prop (j.act k (J.proj x)).prop)
  have he := hz k _ (J.diff x)
  rw [map_sub] at he
  have ht := Z.sub_mem he (J.diff (h.act k x))
  change π k x - π k (J.proj x) - (π k x - (J.proj (h.act k x)).val) ∈ Z at ht
  rw [sub_sub_sub_cancel_left] at ht
  exact ht

end Actions
end Lowest

section Compact

variable [TopologicalSpace K] [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]
  [CompactSpace K] [SecondCountableTopology K] (μ : Measure K)
  [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [NeZero μ]
  [UniformSpace M] [IsUniformAddGroup M] [PolynormableSpace ℂ M]
  [T2Space M] [CompleteSpace M] [FirstCountableTopology M]
  {π : K →* (M →L[ℂ] M)} (hc : ∀ x, Continuous fun k ↦ π k x)
  {D Z : Submodule ℂ M} [FiniteDimensional ℂ D]
  (h : InvariantUnder π D) (hz : InvariantUnder π Z)

include μ hc h hz in
theorem compact_lowest : ∃ J : Lowest D Z, InvariantUnder π J.space := by
  obtain ⟨T, ht, hm, he⟩ := compact_projection μ hc h
    (N := D ⊓ Z) (fun k _ hx ↦ ⟨h k _ hx.1, hz k _ hx.2⟩) inf_le_left
  let p := D.subtype - T
  have hi : LinearMap.range p ≤ D := by
    rintro _ ⟨x, rfl⟩
    exact D.sub_mem x.prop (hm x).1
  refine ⟨⟨LinearMap.range p, hi, ?_, p.rangeRestrict, ?_⟩, ?_⟩
  · rintro _ ⟨x, rfl⟩ hx
    have hy : x.val ∈ Z := (sub_add_cancel x.val (T x)) ▸ Z.add_mem hx (hm x).2
    exact sub_eq_zero.mpr (he x ⟨x.prop, hy⟩).symm
  · intro x
    change x.val - (x.val - T x) ∈ Z
    rw [sub_sub_cancel]
    exact (hm x).2
  rintro k _ ⟨x, rfl⟩
  refine ⟨h.act k x, ?_⟩
  change π k x - T (h.act k x) = π k (x.val - T x)
  rw [map_sub, ht]

end Compact
end BMSZ.Howe
