import CombUnipotent.Analysis.IntegralTenWeakAction

/-! # The annihilator on compact finite vectors equals the smooth annihilator -/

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
variable {R : Type*} [Ring R] [Algebra ℂ R] {d : R →ₐ[ℂ] Module.End ℂ X}
variable {K : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  {dk : Measure K} {i : K →* G}
variable [IsTopologicalGroup K] [BorelSpace K] [CompactSpace K] [IsFiniteMeasure dk]
  [dk.IsMulRightInvariant] [dk.IsOpenPosMeasure]

def algebraicAnn (i : K →* G) (t : G →* (X →L[ℂ] X))
    (d : R →ₐ[ℂ] Module.End ℂ X) : Set R :=
  {r | ∀ x, FiniteOrbit i t x → d r x = 0}

variable [IsTopologicalAddGroup X] [SeparatingDual ℂ X]

theorem finite_detects (hs : ∀ x, Continuous fun k ↦ t (i k)⁻¹ x)
    (ha : Accepts dk (fun k ↦ (i k)⁻¹) t {κ | Continuous κ})
    (hsep : (OpenCell.Kernels.algebra (K := K)).SeparatesPoints)
    (L : X →L[ℂ] ℂ) (h : ∀ x, FiniteOrbit i t x → L x = 0) (x : X) : L x = 0 := by
  have hm (κ : K → ℂ) (hk : Continuous κ) (hf : FiniteKernel κ) :
      (∫ k, κ k * L (t (i k)⁻¹ x) ∂dk) = 0 := by
    obtain ⟨v,hv,he⟩ := orbit_of_average hs ha hk hf x
    exact (he L).symm.trans (h v hv)
  have ht := OpenCell.Kernels.detect hsep (L.continuous.comp (hs x)) hm 1
  simp only [Function.comp_apply,map_one,inv_one] at ht
  exact ht

variable [ContinuousSMul ℂ X] [BaireSpace X]

theorem Derived.annihilator_eq (h : Derived t d)
    (hs : ∀ x, Continuous fun k ↦ t (i k)⁻¹ x)
    (ha : Accepts dk (fun k ↦ (i k)⁻¹) t {κ | Continuous κ})
    (hsep : (OpenCell.Kernels.algebra (K := K)).SeparatesPoints) :
    algebraicAnn i t d = annihilator d := by
  ext r
  refine ⟨fun hr x ↦ ?_,fun hr x _ ↦ hr x⟩
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  rw [map_zero]
  let f : X →L[ℂ] ℂ := ⟨L.toLinearMap.comp (d r),h.weak r L⟩
  refine finite_detects hs ha hsep f ?_ x
  intro y hy
  change L (d r y) = 0
  rw [hr y hy,map_zero]

end InductionStep

end BMSZ.Analysis.SectionTen
