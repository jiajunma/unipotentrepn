import CombUnipotent.Analysis.IntegralTenMetricEigen

/-! # Schur uniqueness for admissible irreducible smooth representations -/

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

include b c

theorem closed (z : ℂ) : IsClosed (proportionalSpace B C z : Set X) := by
  have e : (proportionalSpace B C z : Set X) =
      ⋂ y : X, {x | C x y = z * B x y} := by
    ext x
    rw [Set.mem_iInter]
    exact LinearMap.ext_iff
  rw [e]
  exact isClosed_iInter fun y ↦ isClosed_eq
    (c.continuous.comp (continuous_id.prodMk continuous_const))
    (continuous_const.mul (b.continuous.comp (continuous_id.prodMk continuous_const)))

theorem stable (z : ℂ) : ∀ g x, x ∈ proportionalSpace B C z →
    t g x ∈ proportionalSpace B C z := by
  intro g x hx
  change C x = _ at hx
  refine LinearMap.ext fun y ↦ ?_
  have e : t g (t g⁻¹ y) = y := by
    change (t g * t g⁻¹) y = _
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl
  change C (t g x) y = z * B (t g x) y
  rw [← e,c.invariant,b.invariant,hx]
  rfl

variable {K : Type*} [Group K] {i : K →* G}
variable [TopologicalSpace K] [MeasurableSpace K] [IsTopologicalGroup K] [BorelSpace K]
  [CompactSpace K] {dk : Measure K} [IsFiniteMeasure dk]
  [dk.IsMulRightInvariant] [dk.IsOpenPosMeasure]
 [dk.IsInvInvariant]

omit [dk.IsMulRightInvariant] in
theorem proportional (hn : Nontrivial X) (ha : Admissible dk i t)
    (hs : ∀ x, Continuous fun k ↦ t (i k)⁻¹ x)
    (hsep : (OpenCell.Kernels.algebra (K := K)).SeparatesPoints)
    (hi : Positive.Irreducible (fun g ↦ (t g).toLinearMap)) :
    ∃ z : ℂ, z ≠ 0 ∧ ∀ x y, C x y = z * B x y := by
  obtain ⟨S,hS,hs',h⟩ := block b c hn ha hs hsep
  obtain ⟨z,x,hz,hx,he⟩ := eigenvector b c S h
  have ht := (hi _ (closed b c z) (stable b c z)).resolve_left (by
    intro e
    have hm : x ∈ proportionalSpace B C z := he
    rw [e] at hm
    exact hx hm)
  refine ⟨z,hz,fun u v ↦ ?_⟩
  have hu : C u = z • B u := show u ∈ proportionalSpace B C z from ht.symm ▸ Submodule.mem_top
  exact DFunLike.congr_fun hu v

end Metric

end InductionStep

end BMSZ.Analysis.SectionTen
