import CombUnipotent.Theory.GoodIntegralPathRecovery

/-! # The compact family of derivatives defines a continuous linear map into the section space -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

namespace Directional

open ContDiff

variable {K : Type} [TopologicalSpace K] [Group K] [IsTopologicalGroup K]

variable {C : CompactCoordinates K} {f : K → ℝ → ℂ} {P : Subgroup K} {a : P → ℂ}
  {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [CompleteSpace E] [FirstCountableTopology E]
  {l : E →L[ℂ] C(K,ℂ)}

theorem value_test (h : Joint C f)
    (hf : ∀ p : P, ∀ k t, f (p.val*k) t = a p * f k t)
    (p : P) (k : K) (t : ℝ) : Joint.time f (p.val*k) t = a p * Joint.time f k t := by
  have he := (h.time_derivative k t).const_mul (a p)
  have tr := h.time_derivative (p.val*k) t
  rw [show f (p.val*k) = fun z ↦ a p * f k z from funext (hf p k)] at tr
  exact tr.unique he

theorem Joint.lifted (h : Joint C f)
    (hf : ∀ p : P, ∀ k t, f (p.val*k) t = a p * f k t)
    (hi : Function.Injective l)
    (hl : FullScalar l P a (Extension.smooth {d | Direction d})) :
    ∃ T : Test →L[ℂ] E, ∀ H k, l (T H) k = H (h.path k) := by
  let e (k : K) := (ContinuousMap.evalCLM ℂ k).comp l
  refine lift_tests e h.path (fun _ _ z ↦ hi (ContinuousMap.ext z)) ?_
  intro H
  let v : C(K,ℂ) := ⟨fun k ↦ H (h.path k),H.continuous.comp h.path.continuous⟩
  have hv : v ∈ Set.range l := by
    refine (hl v).mpr ⟨h.path_smooth H,fun p k ↦ ?_⟩
    have he : h.path (p.val*k) = a p • h.path k :=
      ContinuousMap.ext fun t ↦ hf p k t
    change H (h.path (p.val*k)) = a p * H (h.path k)
    rw [he,map_smul,smul_eq_mul]
  obtain ⟨x,hx⟩ := hv
  exact ⟨x,fun k ↦ congrArg (fun g : C(K,ℂ) ↦ g k) hx⟩

end Directional

end BMSZ.Theory.GoodIntegral
