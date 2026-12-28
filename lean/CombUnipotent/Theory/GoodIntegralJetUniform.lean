import CombUnipotent.Theory.GoodIntegralJetPolar

/-! # Compact families of scalarized directional derivatives -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Filter Topology BoundedContinuousFunction
open scoped Classical ContDiff

namespace Directional.Profile

variable {H Λ : Type} [Group H] [TopologicalSpace H] [TopologicalSpace Λ]
  {X K : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace K] [CompactSpace K]
  {a : Λ → H → ℂ}

def jet : List (Axis H) → (H → ℂ) → H → ℂ
  | [], f => f
  | d :: ds, f => fun y ↦ deriv (fun t ↦ jet ds f (y * d.val t)) 0

/-- Smoothness in every finite product of directions, uniformly on
a compact family of base points and a fixed set of scalarizations. -/
def Regular (a : Λ → H → ℂ) : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (K : Type) [TopologicalSpace K] [CompactSpace K]
    (u : X → K → H), Schwartz.Word u → ∃ v : X → Λ →ᵇ C(K,ℂ),
      ContDiff ℝ ∞ v ∧ ∀ x l k, v x l k = a l (u x k)

theorem Regular.jets (h : Regular a) (ds : List (Axis H)) {u w : X → K → H}
    (hu : Schwartz.Word u) (hw : Schwartz.Word w) :
    ∃ v : X → Λ →ᵇ C(K,ℂ), ContDiff ℝ ∞ v ∧
      ∀ x l k, v x l k = jet ds (fun y ↦ a l (y * w x k)) (u x k) := by
  induction ds generalizing X with
  | nil => exact h X K _ (hu.mul hw)
  | cons d ds ih =>
    have h₁ := (hu.change (ContinuousLinearMap.snd ℝ ℝ X) continuous_id).mul
      (Schwartz.Word.line d.val d.prop (ContinuousLinearMap.fst ℝ ℝ X))
    have h₂ := hw.change (ContinuousLinearMap.snd ℝ ℝ X) continuous_id
    obtain ⟨v,hv,he⟩ := ih h₁ h₂
    refine ⟨fun x ↦ fderiv ℝ v (0,x) (1,0),?_,fun x l k ↦ ?_⟩
    · have hc : ContDiff ℝ ∞ (fun x : X ↦ fderiv ℝ v (0,x)) :=
        (hv.fderiv_right (by simp)).comp (contDiff_const.prodMk contDiff_id)
      exact hc.clm_apply contDiff_const
    · have h' := Schwartz.point_deriv hv x l k
      simp only [he] at h'
      exact h'.deriv.symm

end Directional.Profile

end BMSZ.Theory.GoodIntegral
