import CombUnipotent.Analysis.OpenCellGeometryChart

/-! # Right differentiation of the two section models -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Filter Topology

variable {G H Y E F W : Type*} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {M : Model H Y F W χ ρ}

theorem Schwartz.continuous_elementary [IsTopologicalAddGroup E]
    {P : Type*} [AddCommGroup P] [Module ℂ P] [TopologicalSpace P]
    {κ : Y → ℝ} (S : Schwartz M κ P) (x : E) : Continuous (M.elementary x) := by
  have h := S.sections.continuous.comp (S.e.continuous.comp
    (continuous_pureTensor.comp (continuous_const (y := x) |>.prodMk continuous_id)))
  exact h.congr (fun f ↦ S.pure x f)

/-- Scalar and vector versions of a right differential operator. -/
structure Matched (M : Model H Y F W χ ρ) (L : F →L[ℂ] F) (R : W →L[ℂ] W) : Prop where
  pure : ∀ x f, R (M.elementary x f) = M.elementary x (L f)
  commute : ∀ g w, R (M.δ g w) = M.δ g (R w)

namespace Matched

variable {L L' : F →L[ℂ] F} {R R' : W →L[ℂ] W}

theorem right (M : Model H Y F W χ ρ) (k : H) : Matched M (M.L k) (M.R k) where
  pure x f := by
    apply M.fib.separate
    intro y
    rw [M.rightW,M.pure,M.pure,M.rightF]
  commute g w := (M.commuting k g w).symm

theorem comp (a : Matched M L R) (b : Matched M L' R') :
    Matched M (L.comp L') (R.comp R') where
  pure x f := by simp only [ContinuousLinearMap.comp_apply,b.pure,a.pure]
  commute g w := by simp only [ContinuousLinearMap.comp_apply,b.commute,a.commute]

/-- The two strong difference quotients only need to converge pointwise.
No uniform convergence on a family of translated sections is used. -/
theorem derivative [T2Space W] (hc : ∀ x, Continuous (M.elementary x))
    (c : ℝ → H)
    (hL : ∀ f, Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ • (M.L (c t) f - M.L (c 0) f))
      (𝓝[≠] 0) (𝓝 (L f)))
    (hR : ∀ w, Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ • (M.R (c t) w - M.R (c 0) w))
      (𝓝[≠] 0) (𝓝 (R w))) : Matched M L R where
  pure x f := by
    apply tendsto_nhds_unique (hR _)
    have h := ((hc x).tendsto _).comp (hL f)
    simpa only [Function.comp_def,map_smul,map_sub,(right M _).pure] using h
  commute g w := by
    apply tendsto_nhds_unique (hR _)
    have h := ((M.δ g).continuous.tendsto _).comp (hR w)
    simpa only [Function.comp_def,map_smul,map_sub,M.commuting] using h

theorem eval (a : Matched M L R) (x f y g) :
    M.fib.ev y (R (M.δ g (M.elementary x f))) =
      (χ g * M.value (L f) (M.a g y)) • ρ g x := by
  rw [a.commute,a.pure,M.elementary_eval]

end Matched

end BMSZ.Analysis.OpenCell.Induction
