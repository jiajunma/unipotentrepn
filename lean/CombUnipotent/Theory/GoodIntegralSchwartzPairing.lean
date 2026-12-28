import CombUnipotent.Theory.GoodIntegralSchwartzBootstrap

/-! # A continuous compact parameter in the translated differential -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open ContDiff Filter Topology BoundedContinuousFunction
open scoped Classical ComplexConjugate

namespace Schwartz

variable {G : Type} [TopologicalSpace G]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Type} [TopologicalSpace K] [CompactSpace K]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {I : Type} {U : I → E → G →ᵇ C(K,ℂ)} {Q : E → E →L[ℝ] C(K,V)}

/-- Multiply by a differentiated chart coordinate while retaining a
uniform bound on the whole group and the whole compact parameter. -/
theorem make_term (hQ : ContDiff ℝ ∞ Q) (a : V →L[ℝ] ℝ)
    {i : I} (h : Controlled (U i)) :
    ∃ L : E → E →L[ℝ] G →ᵇ C(K,ℂ), Follows U L ∧
      ∀ x y g k, L x y g k = a (Q x y k) • U i x g k := by
  let c := (Complex.ofRealCLM.comp a).compLeftContinuous ℝ K
  have hc : ContDiff ℝ ∞ (fun x ↦ c.comp (Q x)) :=
    contDiff_const.clm_comp hQ
  refine ⟨_,Follows.pair hc h (pairing E C(K,ℂ) (G →ᵇ C(K,ℂ))),fun x y g k ↦ ?_⟩
  change (a (Q x y k) : ℂ) * U i x g k = _
  rw [Complex.real_smul]

end Schwartz

end BMSZ.Theory.GoodIntegral.Directional
