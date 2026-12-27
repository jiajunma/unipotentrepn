import CombUnipotent.Analysis.IntegralTenMetricBlock

/-! # An invariant comparison operator on a finite averaging range -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

variable {G : Type*} [Group G] {X : Type u} [AddCommGroup X] [Module ℂ X]
  [TopologicalSpace X] {t : G →* (X →L[ℂ] X)} {B : Form X}

variable {C : Form X}
namespace Metric

variable (b : UnitaryForm (fun g ↦ t g) B) (c : UnitaryForm (fun g ↦ t g) C)
variable {K : Type*} [Group K] {i : K →* G}
variable [TopologicalSpace K] [MeasurableSpace K] [IsTopologicalGroup K] [BorelSpace K]
  [CompactSpace K] {dk : Measure K} [IsFiniteMeasure dk]
  [dk.IsMulRightInvariant] [dk.IsOpenPosMeasure]
 [dk.IsInvInvariant]

omit [dk.IsMulRightInvariant] in
include b c in
theorem block (hn : Nontrivial X) (ha : Admissible dk i t)
    (hs : ∀ x, Continuous fun k ↦ t (i k)⁻¹ x)
    (hsep : (OpenCell.Kernels.algebra (K := K)).SeparatesPoints) :
    ∃ S : Submodule ℂ X, FiniteDimensional ℂ S ∧ Nontrivial S ∧
      ∀ x ∈ S, ∃ y ∈ S, B y = C x := by
  obtain ⟨κ,hκ,hf,hz⟩ := nonzero (dk := dk) b hn hs hsep
  obtain ⟨P,hP,h⟩ := ha κ hκ hf
  choose v hv hv' using h
  obtain ⟨x,hx⟩ := hz v hv'
  obtain ⟨Q,hQ,ha'⟩ := ha (fun k ↦ conj (κ k⁻¹))
    (continuous_star.comp (hκ.comp continuous_inv))
    (OpenCell.Kernels.conjugate (inverse_kernel hf))
  choose w hw hw' using ha'
  let S := Submodule.span ℂ (Set.range v)
  have hm (u) : v u ∈ S := Submodule.subset_span ⟨u,rfl⟩
  have hl : S ≤ P := Submodule.span_le.mpr (Set.range_subset_iff.mpr hv)
  refine ⟨S,Submodule.finiteDimensional_of_le hl,⟨⟨v x,hm x⟩,0,fun e ↦ hx (congrArg Subtype.val e)⟩,?_⟩
  intro u hu
  induction hu using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨r,rfl⟩ := ha
    obtain ⟨z,hz⟩ := interpolate b Q (C r)
    refine ⟨v z,hm _,?_⟩
    ext1 y
    exact (adjoint b hv' hw' z y).trans
      ((hz _ (hw y)).trans (adjoint c hv' hw' r y).symm)
  | zero => exact ⟨0,zero_mem _,by rw [map_zero,map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha,he⟩ := hx
    obtain ⟨d,hd,hf⟩ := hy
    exact ⟨_,S.add_mem ha hd,by rw [map_add,map_add,he,hf]⟩
  | smul a x _ hx =>
    obtain ⟨y,hy,he⟩ := hx
    exact ⟨_,S.smul_mem a hy,by simp [he]⟩

end Metric

end InductionStep

end BMSZ.Analysis.SectionTen
