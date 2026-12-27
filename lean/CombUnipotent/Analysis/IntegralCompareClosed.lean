import CombUnipotent.Analysis.IntegralCompareGraded
import CombUnipotent.Analysis.IntegralTenNoetherian
import CombUnipotent.Analysis.StarGenerationTransfer

/-! # The intersection filtration is good on a closed invariant subspace -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Layers
open Module
open scoped Classical

open MeasureTheory QuotientDual StarExact
variable {V X H K D : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  [Group H] [Group K] [Fintype D] [TopologicalSpace X]
  {P : Paths V H D} {i : K →* H} {t : H →* (X →L[ℂ] X)} {F : Layers V X}

variable [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] [T2Space X]
  (hF : Good P i t F) {U : Submodule ℂ X}
  (hc : IsClosed (U : Set X)) (hs : ∀ g x, x ∈ U → t g x ∈ U)

omit [PolynormableSpace ℂ X] [T2Space X] in
theorem orbit_of_sub {x : U} (h : FiniteOrbit i (restricted t U hs) x) :
    FiniteOrbit i t x.val := by
  let L := Submodule.span ℂ (Set.range fun k ↦ (restricted t U hs) (i k) x)
  have : FiniteDimensional ℂ L := h
  apply Submodule.finiteDimensional_of_le (S₂ := L.map U.subtype)
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  exact ⟨_,Submodule.subset_span (Set.mem_range_self k),rfl⟩

include hF hc in
theorem Good.cut_good (hu : ∀ a x, x ∈ U → F.act a x ∈ U) :
    Good P i (restricted t U hs) (F.cut U hu) := by
  have := InductionStep.graded_noetherian hF
  have := separating (X := X)
  refine ⟨fun x ↦ Subtype.ext (hF.one x.val),
    fun g l x ↦ Subtype.ext (hF.mul g l x.val),?_,
    fun n k x hx ↦ hF.stable n k _ hx,?_,?_,F.cut_finite U hu⟩
  · obtain ⟨A,hA⟩ := hF.differential
    let B := A.subspace hc hs
    refine ⟨B,funext fun a ↦ LinearMap.ext fun x ↦ Subtype.ext ?_⟩
    have e := B.intertwines_act U.subtypeL (fun _ _ ↦ rfl) A a x
    rw [hA] at e
    exact e
  · intro n
    have := hF.finite n
    exact F.cut_degree U hu n
  · exact fun x hx ↦ hF.exhaustive x.val (orbit_of_sub hs hx)

end BMSZ.Analysis.SectionTen.Moment.Layers
