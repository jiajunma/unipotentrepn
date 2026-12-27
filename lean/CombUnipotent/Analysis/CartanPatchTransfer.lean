import CombUnipotent.Analysis.CartanPatchModulus

/-!
# Angular volume fraction of one transverse patch

The relative size on each regular double orbit is constant. The
singular double orbits enter only through a lower bound after
enlarging the patch by a null image.
-/

noncomputable section
namespace BMSZ.Analysis.Polar.Seed

open RootDensity Real ClassicalSpace Set MeasureTheory
open scoped ENNReal

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {R : Signature} {H : Seed C R}
  {G : Type*} [Group G] [TopologicalSpace G] {M : C.MatrixModel G}
  [IsTopologicalGroup G] [T2Space G] {X : Type*} [TopologicalSpace X]

namespace Patch
variable [MeasurableSpace G] [BorelSpace G] (A : Patch H M X) (hf : R.Fits C)

omit [IsTopologicalGroup G] [T2Space G] [BorelSpace G] in
theorem bounds (hf : R.Fits C) [MeasurableMul (M.compact × M.compact)]
    (dk : Measure (M.compact × M.compact)) [dk.IsMulLeftInvariant] (g : G) :
    dk ((fun z ↦ turn M z g) ⁻¹' (A.param '' A.domain)) ≤ dk (A.saturation A.U) ∧
    dk (A.saturation A.U) ≤ dk ((fun z ↦ turn M z g) ⁻¹'
      (A.param '' A.domain ∪ A.param '' A.singular)) := by
  obtain ⟨l,r,v,hv,rfl⟩ := H.decomposes M hf g
  let k : M.compact × M.compact := (l⁻¹,r)
  have he : (l:G) * H.radial M v * r = turn M k (H.radial M v) := by simp [turn,k]
  rw [he,← measure_preimage_mul dk k (A.saturation A.U)]
  constructor
  · apply measure_mono
    intro z hz
    rw [mem_preimage,turn_mul] at hz
    exact ((A.rectangle hf A.U Subset.rfl (k*z) hv).mp hz).1
  · apply measure_mono
    intro z hz
    rw [mem_preimage,turn_mul]
    exact A.lift_wall _ hz hv

variable [SecondCountableTopology G] (hn : M.Native) (dg : Measure G) [dg.IsHaarMeasure]
    [SigmaFinite dg] [dg.IsMulRightInvariant]

include hn in
theorem transfer (hnul : dg (A.param '' A.singular) = 0) :
    ∃ d : ℝ≥0∞, d ≠ 0 ∧ d ≠ ∞ ∧
      ∀ f : Coord R.rank → ℝ≥0∞, Measurable f →
       (∫⁻ g, f (M.coord R hf g) ∂dg) =
        d * ∫⁻ g in A.param '' A.domain, f (M.coord R hf g) ∂dg := by
  have : CompactSpace M.compact := isCompact_iff_compactSpace.mp (hn.compact R hf)
  have : SecondCountableTopology M.compact := Topology.IsInducing.subtypeVal.secondCountableTopology
  let dk : Measure (M.compact × M.compact) := Measure.haar
  have hb : dk (A.saturation A.U) ≠ 0 := by
    obtain ⟨u,hu⟩ := A.ne
    exact ((A.opened A.U Subset.rfl A.op).measure_pos dk ⟨A.p u,u,hu,rfl⟩).ne'
  have hf' := measure_ne_top dk (A.saturation A.U)
  refine ⟨(dk (A.saturation A.U))⁻¹ * dk univ,
    mul_ne_zero (ENNReal.inv_ne_zero.mpr hf') ((isOpen_univ.measure_pos dk univ_nonempty).ne'),
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hb) (measure_ne_top _ _),?_⟩
  intro f hm
  have hp (k : M.compact × M.compact) : MeasurePreserving (turn M k) dg dg :=
    (measurePreserving_mul_right dg (k.2 : G)).comp
      (measurePreserving_mul_left dg ((k.1⁻¹ : M.compact) : G))
  exact average_squeeze dg dk (turn M) (turn_cont M).measurable hp
    (hm.comp (hn.continuous_coord R hf).measurable)
    (fun k g ↦ congrArg f (coord_turn hf k g))
    (A.open_on hf hn A.source Subset.rfl).measurableSet hnul hb hf' (A.bounds hf dk)

end Patch
end BMSZ.Analysis.Polar.Seed
