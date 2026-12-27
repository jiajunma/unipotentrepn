import CombUnipotent.Analysis.CartanPatchOpen
import CombUnipotent.Analysis.SphericalRootsUnimodular

/-!
# Unimodularity from the matrix decomposition

The modulus is trivial on the angular factors by preservation of a
compact radial neighbourhood. Every positive axis is conjugate to
its inverse by the common inverter.
-/

noncomputable section
namespace BMSZ.Analysis.Polar.Seed

open RootDensity Real ClassicalSpace Set MeasureTheory
open scoped ENNReal

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {R : Signature} {H : Seed C R}
  {G : Type*} [Group G] [TopologicalSpace G] {M : C.MatrixModel G}
  [IsTopologicalGroup G] [T2Space G]

open MeasureTheory.Measure Positive.ClassicalRoots Topology

variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
    (H : Seed C R) (hf : R.Fits C) (hn : M.Native)
    (dg : Measure G) [dg.IsHaarMeasure]

include hf hn dg in
theorem compact_modulus (k : M.compact) : modularCharacter (k : G) = 1 := by
  let s := M.coord R hf ⁻¹' Metric.closedBall (M.coord R hf 1) 1
  have hc : IsCompact s := (hn.proper_coord R hf).isCompact_preimage (isCompact_closedBall _ _)
  have ho : s ∈ 𝓝 (1 : G) := (hn.continuous_coord R hf).continuousAt.preimage_mem_nhds
    (Metric.closedBall_mem_nhds _ one_pos)
  have he : (fun x ↦ x * (k : G)) ⁻¹' s = s := by
    ext x
    have ht := M.coord_compact R hf 1 k x
    rw [Subgroup.coe_one,one_mul] at ht
    simp only [s,mem_preimage,ht]
  have hm : dg.map (fun x ↦ x * (k : G)) = (modularCharacter (k:G) : ℝ≥0∞) • dg := by
    change _ = modularCharacterFun (k : G) • dg
    rw [modularCharacterFun_eq_haarScalarFactor dg]
    exact isMulLeftInvariant_eq_smul _ _
  exact ENNReal.coe_eq_one.mp (scalar_one dg (measurable_id.mul measurable_const) hm hc ho he)

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [T2Space G] [FiniteDimensional ℂ V] in
theorem axis_modulus (M : C.MatrixModel G) (v : Coord R.rank) :
    modularCharacter (H.radial M v) = 1 := by
  let g := H.radial M v
  have h : (M.L:G) * g = g⁻¹ * M.L := by
    apply M.rep.injective
    simp only [g,map_mul,map_inv,M.rep_L,radial,M.rep.apply_symm_apply]
    exact (mul_inv_eq_iff_eq_mul).mp (H.axis_inv v)
  have hm : modularCharacter g = modularCharacter g⁻¹ := by
    have he := congrArg modularCharacter h
    rw [map_mul,map_mul,mul_comm] at he
    exact mul_right_cancel₀ (modularCharacterFun_pos (M.L:G)).ne' he
  have he : modularCharacter g * modularCharacter g = 1 := by
    conv_lhs => rhs; rw [hm]
    rw [← map_mul,mul_inv_cancel,map_one]
  exact (sq_eq_sq₀ (show 0 ≤ modularCharacter g from bot_le) zero_le_one).mp
    (by rw [sq,he,one_pow])

include H hf hn in
theorem biinvariant : dg.IsMulRightInvariant := by
  constructor
  intro g
  have h : modularCharacter g = 1 := by
    obtain ⟨l,r,v,_,rfl⟩ := H.decomposes M hf g
    rw [map_mul,map_mul,compact_modulus hf hn dg l,compact_modulus hf hn dg r,H.axis_modulus,
      one_mul,mul_one]
  rw [isMulLeftInvariant_eq_smul (dg.map (· * g)) dg,
    ← modularCharacterFun_eq_haarScalarFactor dg]
  change modularCharacter g • dg = dg
  rw [h,one_smul]

end BMSZ.Analysis.Polar.Seed
