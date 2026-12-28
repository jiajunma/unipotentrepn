import CombUnipotent.Theory.GoodIntegralSourceSections

/-! # Smooth families with arbitrary continuous parameters -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Filter Topology Metric BoundedContinuousFunction
open scoped Classical ContDiff

namespace Directional.Schwartz

variable {X P Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace P] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → P → Y}

/-- Locally in the parameter, the family factors through a normed
parameter space in which the dependence is jointly smooth. -/
def Parameter (f : X → P → Y) : Prop :=
  ∀ p : P, ∃ (D : Type) (_ : NormedAddCommGroup D) (_ : NormedSpace ℝ D)
    (u : P → D) (F : X × D → Y),
      ContinuousAt u p ∧ ContDiff ℝ ∞ F ∧ ∀ᶠ q in 𝓝 p, ∀ x, f x q = F (x,u q)

def UniformSupport (f : X → P → Y) : Prop :=
  ∀ x, ∃ S : Set P, IsCompact S ∧ ∀ᶠ y in 𝓝 x, ∀ p ∉ S, f y p = 0

def partialMap (f : X → P → Y) (x : X) (p : P) := fderiv ℝ (fun z ↦ f z p) x

theorem Parameter.joint (h : Parameter f) : Continuous (Function.uncurry f) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨x,p⟩
  obtain ⟨D,_,_,u,F,hu,hF,he⟩ := h p
  have hv : ContinuousAt (fun z : X × P ↦ (z.1,u z.2)) (x,p) :=
    continuous_fst.continuousAt.prodMk (hu.comp continuous_snd.continuousAt)
  apply (hF.continuous.continuousAt.comp hv).congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.eventually he] with z hz
  exact hz z.1

theorem Parameter.point (h : Parameter f) (p : P) : ContDiff ℝ ∞ (fun x ↦ f x p) := by
  obtain ⟨D,_,_,u,F,_,hF,he⟩ := h p
  have e : (fun x ↦ f x p) = fun x ↦ F (x,u p) := funext he.self_of_nhds
  rw [e]
  exact hF.comp (contDiff_id.prodMk contDiff_const)

theorem Parameter.derive (h : Parameter f) : Parameter (partialMap f) := by
  intro p
  obtain ⟨D,_,_,u,F,hu,hF,he⟩ := h p
  refine ⟨D,inferInstance,inferInstance,u,fun z ↦ fderiv ℝ (fun x ↦ F (x,z.2)) z.1,hu,?_,?_⟩
  · have h' : ContDiff ℝ ∞ (fun z : (X × D) × X ↦ F (z.2,z.1.2)) :=
      hF.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    exact h'.fderiv (f := fun z : X × D ↦ fun x ↦ F (x,z.2)) (g := Prod.fst)
      contDiff_fst (by simp)
  · filter_upwards [he] with q hq
    intro x
    unfold partialMap
    rw [show (fun z ↦ f z q) = fun z ↦ F (z,u q) from funext hq]

theorem UniformSupport.derive (h : UniformSupport f) : UniformSupport (partialMap f) := by
  intro x
  obtain ⟨S,hS,hf⟩ := h x
  refine ⟨S,hS,?_⟩
  filter_upwards [hf.eventually_nhds] with y hy
  intro p hp
  have hz : (fun z ↦ f z p) =ᶠ[𝓝 y] fun _ ↦ 0 := hy.mono fun _ hy ↦ hy _ hp
  rw [partialMap,hz.fderiv_eq]
  simp

end Directional.Schwartz

end BMSZ.Theory.GoodIntegral
