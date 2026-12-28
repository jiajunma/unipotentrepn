import CombUnipotent.Theory.GoodIntegralAverageValues

/-! # Right translation on the quotient determined by scalar values -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Filter Topology Metric BoundedContinuousFunction
open scoped Classical ContDiff

namespace Directional.Schwartz

variable {X P G V A : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace P] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {B : G →* A} {u : V → G} {w a : X → P → G}
open MeasureTheory
variable {J T L D F S : Type}
  [NormedAddCommGroup T] [NormedSpace ℝ T] {q : J → T → G}
  [AddCommGroup L] [Module ℂ L] [UniformSpace L]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F]
  [Group S] [MeasurableSpace S] {ds : Measure S} {θ : S → ℂ}
  {M : G →* (D →L[ℝ] D)} {η : S →* G} {v : F → G → ℂ} {e : G → L →L[ℂ] ℂ}

variable [IsUniformAddGroup F] [PolynormableSpace ℂ F] [FirstCountableTopology F]
  [CompleteSpace F]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem action_of_values (V : F →L[ℂ] G → ℂ) (hi : Function.Injective V)
    (h : ∀ g : G, ∀ f, ∃ w, ∀ y, V w y = V f (y*g)) :
    ∃ R : G →* (F →L[ℂ] F), ∀ g f y, V (R g f) y = V f (y*g) := by
  choose T ht using h
  have := frechet_baire F
  have point (g : G) : ∃ A : F →L[ℂ] F, ∀ f y, V (A f) y = V f (y*g) := by
    let A : F →ₗ[ℂ] F := {
      toFun := T g
      map_add' := fun x y ↦ hi (funext fun z ↦ by
        simp only [ht,map_add,Pi.add_apply])
      map_smul' := fun c x ↦ hi (funext fun z ↦ by
        simp only [ht,map_smul,Pi.smul_apply,RingHom.id_apply]) }
    have hc : Continuous A := by
      refine QuotientDual.continuous_of_graph A ?_
      intro x y z hx hy
      apply hi
      funext k
      have l := ((continuous_apply (k*g)).comp V.continuous).continuousAt.tendsto.comp hx
      have r := ((continuous_apply k).comp V.continuous).continuousAt.tendsto.comp hy
      rw [show V (A x) k = V x (k*g) from ht g x k]
      exact tendsto_nhds_unique l (r.congr' (Eventually.of_forall fun n ↦ ht g (z n) k))
    exact ⟨⟨A,hc⟩,ht g⟩
  choose R hR using point
  let a : G →* (F →L[ℂ] F) := {
    toFun := R
    map_one' := ContinuousLinearMap.ext fun f ↦ hi (funext fun y ↦ by
      change V (R 1 f) y = V f y
      rw [hR,mul_one])
    map_mul' := fun g k ↦ ContinuousLinearMap.ext fun f ↦ hi (funext fun y ↦ by
      change V (R (g*k) f) y = V (R g (R k f)) y
      rw [hR,hR,hR,mul_assoc]) }
  exact ⟨a,hR⟩

omit [IsTopologicalGroup G] in
theorem Full.action (h : Full (size M) e) (V : F →L[ℂ] G → ℂ)
    (Z : Packing.Source L M η ds θ q V) (hz : Z.sample = e) :
    ∃ R : G →* (F →L[ℂ] F), ∀ g f y, V (R g f) y = V f (y*g) := by
  apply action_of_values V Z.separate
  intro g f
  obtain ⟨a,rfl⟩ := Z.onto f
  obtain ⟨b,hb⟩ := h.realizes _ ((h.rapid a).shift g⁻¹)
  refine ⟨Z.map b,fun y ↦ ?_⟩
  simp only [Z.formula,hz,hb,mul_inv_rev,mul_assoc]

end Directional.Schwartz

end BMSZ.Theory.GoodIntegral
