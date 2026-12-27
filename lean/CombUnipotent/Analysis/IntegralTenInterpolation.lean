import CombUnipotent.Analysis.IntegralTenTest
import CombUnipotent.Analysis.OpenCellGeometryKernels

/-! # Finite compact averages detect closed subspaces of a unitary representation -/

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

variable (b : UnitaryForm (fun g ↦ t g) B)

include b in
theorem interpolate (S : Submodule ℂ X) [FiniteDimensional ℂ S] (L : X →ₗ[ℂ] ℂ) :
    ∃ u, ∀ x ∈ S, B u x = L x := by
  let R : X →ₗ⋆[ℂ] Module.Dual ℂ S :=
    { toFun := fun u ↦ (B u).comp S.subtype
      map_add' := fun x y ↦ by ext z; simp
      map_smul' := fun a x ↦ by ext z; simp }
  have h : L.comp S.subtype ∈ LinearMap.range R := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro φ hφ
    obtain ⟨x,rfl⟩ := (Module.evalEquiv ℂ S).surjective φ
    have hx : B x x = 0 :=
      ((LinearMap.range R).mem_dualAnnihilator _).mp hφ (R x) ⟨x,rfl⟩
    have h₀ : (x : X) = 0 := by
      by_contra hn
      have := b.positive _ hn
      simp [hx] at this
    change L x = 0
    rw [h₀,map_zero]
  obtain ⟨u,hu⟩ := h
  exact ⟨u,fun x hx ↦ DFunLike.congr_fun hu ⟨x,hx⟩⟩

variable {K : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  {dk : Measure K} {i : K →* G}

include b in
theorem represent (ha : Admissible dk i t)
    (hc : Accepts dk i t {κ | Continuous κ})
    (L : X →L[ℂ] ℂ) {κ : K → ℂ} (hk : Continuous κ) (hf : FiniteKernel κ) :
    ∃ y, ∀ x, B y x = ∫ k, κ k * L (t (i k)⁻¹ x) ∂dk := by
  obtain ⟨S,hS,h⟩ := ha _ hk hf
  obtain ⟨z,hz⟩ := interpolate b S L.toLinearMap
  obtain ⟨y,hy⟩ := hc (fun k ↦ conj (κ k)) (continuous_star.comp hk) z
  refine ⟨y,fun x ↦ ?_⟩
  obtain ⟨v,hv,hv'⟩ := h x
  let f (a : X) : X →L[ℂ] ℂ := ⟨B a,b.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have he := hy (f x)
  change B x y = ∫ k, conj (κ k) * B x (t (i k) z) ∂dk at he
  rw [← b.hermitian y x,he,← integral_conj,← hv' L,← show B z v = L v from hz v hv]
  rw [show B z v = _ from hv' (f z)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
  dsimp only
  rw [map_mul,starRingEnd_self_apply,b.hermitian]
  change _ = κ k * B z (t (i k)⁻¹ x)
  rw [← b.invariant (i k) z]
  change _ = κ k * B _ ((t (i k) * t (i k)⁻¹) x)
  rw [← map_mul,mul_inv_cancel,map_one]
  rfl

end InductionStep

end BMSZ.Analysis.SectionTen
