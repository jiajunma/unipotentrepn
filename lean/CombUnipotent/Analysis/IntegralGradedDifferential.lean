import CombUnipotent.Analysis.IntegralGradedOrbit
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Lie operators from matrix coefficients and descent through intertwiners -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment
open Module
open scoped Classical

variable {V X Y : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
variable {D I : Type*} [Fintype I]
  [TopologicalSpace X] [TopologicalSpace Y]
  {t : D → X →L[ℂ] X} {r : D → Y →L[ℂ] Y}

/-- Each complexified Lie algebra direction uses a fixed finite family
of real one-parameter curves and complex coefficients. -/
structure Paths (V D I : Type*) [AddCommGroup V] [Module ℂ V] where
  line : I → ℝ → D
  coeff : Coordinate V → I → ℂ

variable (P : Paths V D I)

/-- A weak realization of the derivatives on the full representation. -/
structure Differential (P : Paths V D I) (t : D → X →L[ℂ] X) where
  atLine : I → Module.End ℂ X
  deriv : ∀ i (x : X) (L : X →L[ℂ] ℂ),
    HasDerivAt (fun u : ℝ ↦ L (t (P.line i u) x)) (L (atLine i x)) 0

namespace Differential
variable {P} (A : Differential P t)

def act (a : Coordinate V) : Module.End ℂ X := ∑ i, P.coeff a i • A.atLine i

@[simp] theorem act_apply (a : Coordinate V) (x : X) :
    A.act a x = ∑ i, P.coeff a i • A.atLine i x := by
  simp [act,LinearMap.sum_apply]

variable [SeparatingDual ℂ Y] (q : X →L[ℂ] Y) (he : ∀ g x, q (t g x) = r g (q x))

omit [Fintype I] [SeparatingDual ℂ Y] in
include he in
theorem descend_deriv (i : I) (x : X) (L : Y →L[ℂ] ℂ) :
    HasDerivAt (fun u : ℝ ↦ L (r (P.line i u) (q x))) (L (q (A.atLine i x))) 0 := by
  simpa only [ContinuousLinearMap.comp_apply,he] using A.deriv i x (L.comp q)

omit [Fintype I] in
include he in
theorem intertwines (B : Differential P r) (i : I) (x : X) :
    q (A.atLine i x) = B.atLine i (q x) := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  exact fun L ↦ (A.descend_deriv q he i x L).unique (B.deriv i _ L)

include he in
theorem intertwines_act (B : Differential P r) (a : Coordinate V) (x : X) :
    q (A.act a x) = B.act a (q x) := by
  simp only [act_apply,map_sum,map_smul,A.intertwines q he B]

omit [Fintype I] [SeparatingDual ℂ Y] in
include A he in
theorem exists_quotient (hs : Function.Surjective q) : Nonempty (Differential P r) := by
  obtain ⟨u,hu⟩ := q.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  have h (y) : q (u y) = y := DFunLike.congr_fun hu y
  refine ⟨⟨fun i ↦ (q.toLinearMap.comp (A.atLine i)).comp u,fun i y L ↦ ?_⟩⟩
  simpa only [h] using! A.descend_deriv q he i (u y) L

end Differential

end BMSZ.Analysis.SectionTen.Moment
