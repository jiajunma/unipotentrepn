import CombUnipotent.Theory.GoodIntegralSchwartzPairing
import CombUnipotent.Theory.GoodIntegralSchwartzGraph

/-! # First derivatives along a product in the weighted graph -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open ContDiff Filter Topology BoundedContinuousFunction
open scoped Classical ComplexConjugate

namespace Schwartz

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Type} [TopologicalSpace K] [CompactSpace K]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {r : G → ℝ} {D : Set (ℝ → G)} {u : V → G}
  {a : E → K → G} {Q : E → E →L[ℝ] C(K,V)}
  {U : List ↥D → E → G →ᵇ C(K,ℂ)}

/-- Differentiate the finite product at the identity. Simultaneously
express the differential in directions depending continuously on the
compact parameter and with a fixed weight at each evaluation point. -/
theorem product_first (hu : Extension.Product D u) (z : jets r D) (w : List ↥D)
    (hQ : ContDiff ℝ ∞ Q) (b : G → ℂ) (hU : ∀ j, Controlled (U j))
    (he : ∀ j x g k, U j x g k = b g * z.val j 0 (g⁻¹ * a x k)) :
    ∃ (L : G → V →L[ℝ] ℂ) (M : E → E →L[ℝ] G →ᵇ C(K,ℂ)), Follows U M ∧
      (∀ g, HasFDerivAt (fun y ↦ z.val w 0 (g * u y)) (L g) 0) ∧
      ∀ x y g k, M x y g k = b g * L (g⁻¹ * a x k) (Q x y k) := by
  induction hu with
  | unit =>
    exact ⟨fun _ ↦ 0,fun _ ↦ 0,.zero,fun _ ↦ hasFDerivAt_const _ _,
      fun x y g k ↦ by simp⟩
  | @step u hu d hd hv l ih =>
    obtain ⟨L,M,hM,hL,hm⟩ := ih
    let i := (⟨d,hv⟩ : D) :: w
    obtain ⟨N,hN,hn⟩ := make_term hQ l (hU i)
    obtain ⟨A,hA,hz,hz'⟩ := Extension.line_variation hd (z.val i 0).continuous
      (Extension.Direction.full hd (z.prop.2 w ⟨d,hv⟩))
    refine ⟨fun g ↦ L g + l.smulRight (z.val i 0 g),_,hM.add hN,fun g ↦ ?_,fun x y g k ↦ ?_⟩
    · have hc : Continuous (fun y ↦ A (g*u y,l y)) :=
        hA.comp ((continuous_const.mul hu.continuous).prodMk l.continuous)
      have h' := (hL g).add (Extension.first_linear hc.continuousAt l)
      simpa only [← mul_assoc,hz',map_zero,hu.zero,mul_one,hz,Pi.add_def] using h'
    · change M x y g k + N x y g k = b g * (L (g⁻¹ * a x k) (Q x y k) +
        l (Q x y k) • z.val i 0 (g⁻¹ * a x k))
      rw [hm,hn,he,mul_add,mul_smul_comm]

end Schwartz

end BMSZ.Theory.GoodIntegral.Directional
