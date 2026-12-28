import CombUnipotent.Theory.GoodIntegralSchwartzProduct
import CombUnipotent.Theory.GoodIntegralSchwartzVelocity

/-! # Uniform smoothness of the translated weighted graph -/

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
  {a : E → K → G}
  {U : List ↥D → E → G →ᵇ C(K,ℂ)}
  {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {B : G →* A}

/-- A finite exponential chart suffices for a compact family of
arbitrary words. No bound on the number of factors is needed. -/
theorem word_smooth (hu : Extension.Product D u) (z : jets r D)
    (ha : Word a) (hB : Continuous B) {v : A → V}
    (hv : v 1 = 0) (hv' : ContDiffAt ℝ ∞ v 1)
    (hvu : ∀ᶠ g in 𝓝 1, u (v (B g)) = g)
    (b : G → ℂ) (hU : ∀ j, Controlled (U j))
    (he : ∀ j x g k, U j x g k = b g * z.val j 0 (g⁻¹ * a x k)) :
    ∀ w, ContDiff ℝ ∞ (U w) := by
  obtain ⟨P,hP,ep⟩ := ha.velocity hB (fderiv ℝ v 1)
  apply bootstrap
  intro w
  obtain ⟨L,M,hM,hL,hm⟩ := product_first hu z w hP b hU he
  refine ⟨M,hM,fun g k x ↦ ?_⟩
  have hc : Continuous (fun t ↦ g⁻¹ * a t k) :=
    continuous_const.mul (ha.continuous.comp (continuous_id.prodMk continuous_const))
  have hd := Extension.translated hv hv' hvu hL hc (ep g k).1 x
  simp only [he]
  convert hd.const_mul (b g) using 1
  · rfl
  ext y
  change M x y g k = b g * L (g⁻¹ * a x k)
    (fderiv ℝ v 1 (B (g⁻¹ * a x k)⁻¹ * fderiv ℝ (fun t ↦ B (g⁻¹ * a t k)) x y))
  rw [hm,(ep g k).2]

end Schwartz

end BMSZ.Theory.GoodIntegral.Directional
