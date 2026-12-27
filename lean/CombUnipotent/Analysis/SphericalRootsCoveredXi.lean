import CombUnipotent.Analysis.SphericalRootsCover

/-! # Spherical averages and the split-plane exception under compact covers -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal

variable {G H : Type*} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H]

namespace Cover
variable (L : Cover G H) {K : Subgroup H}

def axial (A : RegularPlane.Axis H) : RegularPlane.Axis G where
  t := A.t ∘ L.proj
  cont := A.cont.comp L.cont
  proper _ hu := L.proper.isCompact_preimage (A.proper _ hu)
  shift r := by
    obtain ⟨h,hh⟩ := A.shift r
    obtain ⟨g,hg⟩ := L.onto h
    exact ⟨g,fun x ↦ by simp only [Function.comp_apply,map_mul,hg,hh]⟩
  dist g x := by simp only [Function.comp_apply,map_mul,map_inv,A.dist]

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] [CompactSpace K]

theorem average (f : K → ℝ) (hf : Continuous f) : letI := L.compact_preimage K
    (∫ k : K.comap L.proj, f (L.proj.subgroupComap K k) ∂probability (K.comap L.proj)) =
      ∫ k, f k ∂probability K := by
  have := L.compact_preimage K
  rw [← L.probability_map K,integral_map (L.compact_cont K).measurable.aemeasurable
    hf.aestronglyMeasurable]

theorem formula {Ξ : H → ℝ} (hf : XiFormula (probability K) Ξ) :
    letI := L.compact_preimage K
    XiFormula (probability (K.comap L.proj)) (Ξ ∘ L.proj) := by
  have := L.compact_preimage K
  refine ⟨fun g ↦ hf.pos _,hf.cont.comp L.cont,?_,?_,?_⟩
  · intro k x
    rw [Function.comp_apply,map_mul]
    exact hf.left (L.proj.subgroupComap K k) _
  · intro g
    rw [Function.comp_apply,map_inv,hf.inv]
    rfl
  intro g x
  simp only [Function.comp_apply,map_mul]
  exact (L.average (fun k : K ↦ Ξ (L.proj g * k * L.proj x))
    (hf.cont.comp ((continuous_const.mul continuous_subtypeVal).mul continuous_const))).trans
      (hf.product _ _)

omit [SecondCountableTopology H] in
include L in
theorem plane {R : Signature} {n : ℕ} {o : Order R n} {B : Subgroup H}
    (C : Triangular.Chart B (w o)) (D : ANCoordinates B K) (dg : Measure G)
    [dg.IsHaarMeasure] : PlaneGeometry R dg := by
  intro hk hp hq
  obtain ⟨hr,hi⟩ := no_roots R hk hp hq
  have : IsEmpty (Fin n) := ⟨fun j ↦ isEmptyElim (o j)⟩
  have := L.push dg
  exact ⟨(L.axial ((line C D hr).axial (dg.map L.proj))).toLength dg⟩

end Cover
end BMSZ.Analysis.Positive.ClassicalRoots
