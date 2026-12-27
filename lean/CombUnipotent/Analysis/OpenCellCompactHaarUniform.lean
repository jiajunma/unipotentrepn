import CombUnipotent.Analysis.OpenCellCompactHaarDerivative

/-! # Injective displacements with bounded Jacobian on a fixed neighbourhood -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace MatrixBox
open ContinuousLinearMap
variable {K A E : Type*} [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [NormedRing A] [NormedAlgebra ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : K →* A} {u : E → K} {v : A → E}
variable [FiniteDimensional ℝ E]


def Shift (u : E → K) (s t : Set E) (g : K) : Prop :=
  ∃ (a : E → E) (b : E → E →L[ℝ] E), Set.InjOn a s ∧ Set.MapsTo a s t ∧
    ∀ x ∈ s, g*u (a x) = u x ∧ HasFDerivAt a (b x) x ∧ 1/2 < |(b x).det|

theorem uniform (S : Extension.MatrixFrame T u) (hT : Continuous T) (hu : Continuous u)
    (hz : u 0 = 1) (hs : ContDiff ℝ ∞ (T ∘ u)) :
    ∃ (s : Set E) (_ : s ∈ 𝓝 0), ∀ᶠ g in 𝓝 (1:K), Shift u s (Metric.closedBall 0 1) g := by
  obtain ⟨v,hv,hvd,hr,hl⟩ := retract S hT hu hz hs
  let F := fun p : A × E ↦ v (p.1 * T (u p.2))
  have hd : ContDiffAt ℝ 1 F (1,0) := shift hs hz hvd
  have h₀ : F (1,0) = 0 := by simp [F,hz,hv]
  have h₁ : ∀ᶠ x in 𝓝 (0:E), F (1,x) = x := by simpa [F] using hl
  let f := fun q : K × E ↦ (T q.1⁻¹,q.2)
  have hf : Tendsto f (𝓝 (1,0)) (𝓝 (1,0)) := by
    simpa only [f,inv_one,map_one,Function.comp_apply,Pi.inv_apply] using
      (((hT.comp continuous_fst.inv).prodMk continuous_snd : Continuous f).tendsto (1,0))
  have h₂ : Tendsto (fun q : K × E ↦ q.1⁻¹ * u q.2) (𝓝 (1,0)) (𝓝 1) := by
    have hcont : Continuous fun q : K × E ↦ q.1⁻¹ * u q.2 :=
      continuous_fst.inv.mul (hu.comp continuous_snd)
    have he := hcont.tendsto (1,0)
    simp only [inv_one,hz,one_mul] at he
    exact he
  have h₃ : Tendsto F (𝓝 (1,0)) (𝓝 0) := by simpa only [h₀] using hd.continuousAt.tendsto
  have h₄ : Tendsto Prod.snd (𝓝 ((1:K),(0:E))) (𝓝 0) := continuous_snd.tendsto _
  have he := ((hf.eventually (jacobian hd h₁)).and (h₂.eventually hr)).and
    (((h₃.comp hf).eventually (Metric.closedBall_mem_nhds 0 zero_lt_one)).and (h₄.eventually hl))
  rw [Filter.Eventually,nhds_prod_eq] at he
  obtain ⟨l,hl',s,hs',h⟩ := mem_prod_iff.mp he
  refine ⟨s,hs',?_⟩
  filter_upwards [hl'] with g hg
  let a := fun x ↦ F (f (g,x))
  have ha (x) (hx : x ∈ s) : g*u (a x) = u x := by
    have hm := (h (show (g,x) ∈ l ×ˢ s from ⟨hg,hx⟩)).1.2
    change u (v (T (g⁻¹ * u x))) = g⁻¹ * u x at hm
    rw [map_mul] at hm
    exact (congrArg (g * ·) hm).trans (mul_inv_cancel_left g (u x))
  refine ⟨a,fun x ↦ (fderiv ℝ F (f (g,x))).comp (inr ℝ A E),?_,?_,?_⟩
  · intro x hx y hy ex
    have hh : u x = u y := (ha x hx).symm.trans (by rw [ex,ha y hy])
    exact ((h (show (g,x) ∈ l ×ˢ s from ⟨hg,hx⟩)).2.2).symm.trans
      ((congrArg (v ∘ T) hh).trans (h (show (g,y) ∈ l ×ˢ s from ⟨hg,hy⟩)).2.2)
  · exact fun x hx ↦ (h (show (g,x) ∈ l ×ˢ s from ⟨hg,hx⟩)).2.1
  · intro x hx
    have hd' := (h (show (g,x) ∈ l ×ˢ s from ⟨hg,hx⟩)).1.1
    exact ⟨ha x hx,partial_right hd'.1,hd'.2⟩

end MatrixBox

end Compact
end BMSZ.Analysis.OpenCell
