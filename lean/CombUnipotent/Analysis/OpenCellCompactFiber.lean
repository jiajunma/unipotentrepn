import CombUnipotent.Analysis.OpenCellCompactMultiplicity

/-! # The compact multiplicity hypothesis for the dual induced space in 7.6 -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Induction

variable {G H Y U V D K L : Type*} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U] [PolynormableSpace ℂ U] [IsUniformAddGroup U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [AddCommGroup D] [Module ℂ D] [UniformSpace D] [IsUniformAddGroup D]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [MeasurableSpace L] [OpensMeasurableSpace L] [CompactSpace L]
  {dl : Measure L} [IsFiniteMeasure dl] [dl.IsOpenPosMeasure]
  {χ : G →* ℂ} {σ : G → U →L[ℂ] U} {N : Induction.Model H Y V D χ σ}
  {j : L →* K} {i₁ : L →* G} {i₂ : K →* H}

omit [IsUniformAddGroup U] [IsTopologicalGroup L] [OpensMeasurableSpace L]
  [CompactSpace L] [IsFiniteMeasure dl] [dl.IsOpenPosMeasure] in
theorem twist (h : Admissible dl i₁ σ) (hc : Continuous (fun l ↦ χ (i₁ l)⁻¹)) :
    Admissible dl i₁ (fun g ↦ χ g • σ g) := by
  intro κ hk hf
  let f (l) := χ (i₁ l)⁻¹
  have h' : FiniteKernel f := by
    have : FiniteDimensional ℂ (Submodule.span ℂ {f}) :=
      Module.Finite.span_of_finite _ (Set.finite_singleton _)
    apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {f})
    apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    apply Submodule.mem_span_singleton.mpr
    refine ⟨f l,funext fun k ↦ ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,f,map_mul,mul_inv_rev]
  obtain ⟨S,hS,hs⟩ := h _ (hk.mul hc) (Kernels.mul hf h')
  refine ⟨S,hS,fun u ↦ ?_⟩
  obtain ⟨v,hv,he⟩ := hs u
  refine ⟨v,hv,fun P ↦ ?_⟩
  rw [he]
  apply integral_congr_ae
  filter_upwards with l
  change κ l * f l * P (σ (i₁ l)⁻¹ u) = κ l * P (f l • σ (i₁ l)⁻¹ u)
  rw [map_smul,smul_eq_mul,mul_assoc]

variable [T2Space U]

omit [IsTopologicalGroup L] in
theorem compact_induction (R : Picture N K)
    (hj : Continuous j) (h : Admissible dl i₁ σ) (hc : Continuous (fun l ↦ χ (i₁ l)⁻¹))
    (hR : ∀ k, N.b (i₂ k) (R.base 1) = R.base k)
    (he : ∀ l, N.a (i₁ l) (R.base (j l)) = R.base 1) :
    QuotientDual.FiniteMultiplicity i₂ N.target := by
  let : Module ℝ U := Module.compHom U (algebraMap ℝ ℂ)
  let : IsScalarTower ℝ ℂ U := IsScalarTower.restrictScalars ℝ ℂ U
  let : LocallyConvexSpace ℝ U :=
    (PolynormableSpace.withSeminorms ℂ U).toLocallyConvexSpace
  have : SeparatingDual ℂ U := ⟨fun x hx ↦
    (RCLike.geometric_hahn_banach_point_point (𝕜 := ℂ) hx).imp
      fun f hf hf' ↦ by simp [hf'] at hf⟩
  let ev := (R.ev 1).toLinearMap
  have e : FiberLaw ev j i₁ i₂ (fun g ↦ χ g • σ g) N.target := by
    intro l w
    change N.fib.ev (R.base 1) (N.R (i₂ (j l)) w.val) =
      (χ (i₁ l) • σ (i₁ l)) (N.fib.ev (R.base 1) w.val)
    rw [N.rightW,hR,← w.property (i₁ l), N.fib.action,he]
    rw [w.property (i₁ l)]
  refine e.finite hj (twist h hc) ?_
  intro w hw
  apply R.detect
  intro k
  have h' : N.fib.ev (R.base 1) (N.R (i₂ k) w.val) = 0 := hw k
  rwa [N.rightW,hR] at h'

end Compact
end BMSZ.Analysis.OpenCell
