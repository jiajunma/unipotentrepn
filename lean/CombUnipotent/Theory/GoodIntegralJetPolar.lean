import CombUnipotent.Theory.GoodIntegralJetSchwartz

/-! # Uniform testing on the polar of a continuous seminorm -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Filter Topology BoundedContinuousFunction
open scoped Classical ContDiff

namespace Directional.Profile

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E]

/-- Only the uniform norm over these functionals will be used. -/
structure Polar (p : Seminorm ℂ E) where
  ev : E →L[ℂ] ℂ
  bound : ∀ x, ‖ev x‖ ≤ p x

instance {p : Seminorm ℂ E} : TopologicalSpace (Polar p) := ⊥

omit [TopologicalSpace E] [IsTopologicalAddGroup E] in
private theorem support_linear (p : Seminorm ℂ E) (x : E) :
    ∃ l : E →ₗ[ℂ] ℂ, (∀ y, ‖l y‖ ≤ p y) ∧ l x = (p x : ℂ) := by
  let := p.toSeminormedAddCommGroup
  let : NormedSpace ℂ E := { norm_smul_le := fun a y ↦ le_of_eq (map_smul_eq_mul p a y) }
  obtain ⟨l,hl,hx⟩ := exists_dual_vector'' ℂ x
  exact ⟨l.toLinearMap,fun y ↦ (l.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) hl),
    hx⟩

theorem norming (p : Seminorm ℂ E) (hp : Continuous p) (x : E) :
    ∃ l : Polar p, ‖l.ev x‖ = p x := by
  obtain ⟨l,hl,hx⟩ := support_linear p x
  have hc : Continuous l := by
    apply continuous_of_continuousAt_zero l
    rw [ContinuousAt,map_zero,tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hl (hp.tendsto' _ _ (map_zero p))
  refine ⟨⟨⟨l,hc⟩,hl⟩,?_⟩
  change ‖l x‖ = _
  rw [hx,Complex.norm_real,Real.norm_of_nonneg (apply_nonneg _ _)]

omit [IsTopologicalAddGroup E] in
theorem in_polar (l : E →L[ℂ] ℂ) :
    ∃ p : Seminorm ℂ E, Continuous p ∧ ∃ a : Polar p, a.ev = l :=
  ⟨(normSeminorm ℂ ℂ).comp l.toLinearMap,l.continuous.norm,⟨l,fun _ ↦ le_rfl⟩,rfl⟩

end Directional.Profile

end BMSZ.Theory.GoodIntegral
