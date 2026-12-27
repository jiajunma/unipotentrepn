import CombUnipotent.Analysis.IntegralTenInterpolation

/-! # Separation by the orthogonal complement in the smooth topology -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

variable {G : Type*} [Group G] {X : Type*} [AddCommGroup X] [Module ℂ X]
  [TopologicalSpace X] {t : G →* (X →L[ℂ] X)} {B : Form X}

def perpendicular (B : Form X) (S : Submodule ℂ X) : Submodule ℂ X :=
  ⨅ x : S, LinearMap.ker (B x)

omit [TopologicalSpace X] in
theorem mem_perpendicular {x : X} {S : Submodule ℂ X} :
    x ∈ perpendicular B S ↔ ∀ y ∈ S, B y x = 0 := by
  simp only [perpendicular,Submodule.mem_iInf,LinearMap.mem_ker,Subtype.forall]

variable (b : UnitaryForm (fun g ↦ t g) B) (S : Submodule ℂ X)
include b

theorem closed_perpendicular : IsClosed (perpendicular B S : Set X) := by
  rw [perpendicular,Submodule.coe_iInf]
  exact isClosed_iInter fun y ↦ isClosed_eq
    (b.continuous.comp (continuous_const.prodMk continuous_id)) continuous_const

theorem stable_perpendicular (h : ∀ g x, x ∈ S → t g x ∈ S) :
    ∀ g x, x ∈ perpendicular B S → t g x ∈ perpendicular B S := by
  intro g x hx
  refine mem_perpendicular.mpr fun y hy ↦ ?_
  have h₀ := b.invariant g (t g⁻¹ y) x
  change B ((t g * t g⁻¹) y) _ = _ at h₀
  rw [← map_mul,mul_inv_cancel,map_one] at h₀
  exact h₀.trans (mem_perpendicular.mp hx _ (h g⁻¹ _ hy))

theorem disjoint_perpendicular {x : X} (hx : x ∈ S) (hy : x ∈ perpendicular B S) : x = 0 := by
  by_contra hn
  have h := b.positive x hn
  rw [mem_perpendicular.mp hy x hx] at h
  exact lt_irrefl _ h

variable {K : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  {dk : Measure K} {i : K →* G}
variable [CompactSpace K] [OpensMeasurableSpace K] [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]
  [IsTopologicalAddGroup X] [PolynormableSpace ℂ X]

theorem separates (hc : IsClosed (S : Set X)) (h : ∀ g x, x ∈ S → t g x ∈ S)
    (ha : Admissible dk i t) (hw : Accepts dk i t {κ | Continuous κ})
    (hs : ∀ x, Continuous fun k ↦ t (i k)⁻¹ x)
    (hsep : (OpenCell.Kernels.algebra (K := K)).SeparatesPoints)
    {x : X} (hx : x ∉ S) :
    ∃ y ∈ perpendicular B S, B y x ≠ 0 := by
  have := separating_quotient hc
  have hn : S.mkQL x ≠ 0 := fun h₀ ↦ hx ((Submodule.Quotient.mk_eq_zero S).mp h₀)
  obtain ⟨L,hL⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hn
  let M := L.comp S.mkQL
  by_contra! e
  have hm (κ : K → ℂ) (hk : Continuous κ) (hf : FiniteKernel κ) :
      (∫ k, κ k * M (t (i k)⁻¹ x) ∂dk) = 0 := by
    obtain ⟨y,hy⟩ := represent b ha hw M hk hf
    rw [← hy]
    apply e y
    refine mem_perpendicular.mpr fun v hv ↦ ?_
    rw [← b.hermitian v y,hy]
    have h₀ (k : K) : M (t (i k)⁻¹ v) = 0 := by
      have hq : S.mkQL (t (i k)⁻¹ v) = 0 :=
        (Submodule.Quotient.mk_eq_zero S).mpr (h _ _ hv)
      exact (congrArg L hq).trans (map_zero L)
    simp only [h₀,mul_zero,integral_zero,map_zero]
  have ht := OpenCell.Kernels.detect hsep (M.continuous.comp (hs x)) hm 1
  simp only [Function.comp_apply,map_one,inv_one] at ht
  exact hL ht

end InductionStep

end BMSZ.Analysis.SectionTen
