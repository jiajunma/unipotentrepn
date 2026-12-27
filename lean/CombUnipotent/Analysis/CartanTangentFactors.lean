import CombUnipotent.Analysis.CartanTangentAngle

/-! # Three factors in the compact linear coordinates -/

noncomputable section
namespace BMSZ.Analysis.Polar.Tangent
open RootDensity Matrix Set

variable {R : Signature} {m : ℕ} {G B : Type*} [Group G] [TopologicalSpace G]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B] {K : Subgroup G}

namespace Frame

structure Radial (T : Frame R m K B) (a : Coord R.rank → G) : Prop where
  smooth : ContDiff ℝ 1 (T.ρ ∘ a)
  deriv : ∀ t v, fderiv ℝ (T.ρ ∘ a) t v = T.ρ (a t) * T.Φ (axis R m v)
  shift : ∀ t u z, T.Φ (leftColumn R m 0 u z) * T.ρ (a t) =
    T.ρ (a t) * T.Φ (leftColumn R m t u z)

variable {T : Frame R m K B} {a : Coord R.rank → G}
  (L : Arc T (left R m)) (D : Arc T (right R m)) (ha : Radial T a)

def factors [IsTopologicalGroup G] [CompactSpace K] {f : Angular R m × Coord R.rank → G}
    (hf : ∀ x, f x = (L.f x.1 : G) * a x.2 * D.f x.1) :
    Factors R m (univ ×ˢ univ) f B where
  ρ := T.ρ
  U := L.val ∘ Prod.fst
  D := (T.ρ ∘ a) ∘ Prod.snd
  V := D.val ∘ Prod.fst
  factor := by
    funext x
    simp only [Pi.mul_apply,Function.comp_apply,hf,map_mul]
    rfl
  differentiable _ _ :=
    ⟨((L.smooth.comp contDiff_fst).differentiable one_ne_zero _),
     ((ha.smooth.comp contDiff_snd).differentiable one_ne_zero _),
     ((D.smooth.comp contDiff_fst).differentiable one_ne_zero _)⟩
  Φ := T.Φ
  inj := T.inj
  b := basis R m
  A := A L D
  Q := fun x ↦ rotation T.ρ T.Φ T.read (D.f x.1)
  unitDet x _ := rotation_det T.ρ T.Φ T.read T.read_apply T.stable T.continuous (D.f x.1)
  z := fun x u j ↦ L.derivL x.1 u.1 (.inl (.inr j))
  left x _ v := by
    have h : DifferentiableAt ℝ L.val x.1 := L.smooth.differentiable one_ne_zero _
    rw [fderiv_comp x h differentiableAt_fst,fderiv_fst,
      ContinuousLinearMap.comp_apply,left_direction L D x.1 v.1 v.2]
    exact (L.logL x.1 v.1).2
  radial x _ v := by
    have h : DifferentiableAt ℝ (T.ρ ∘ a) x.2 := ha.smooth.differentiable one_ne_zero _
    rw [fderiv_comp x h differentiableAt_snd,fderiv_snd,ContinuousLinearMap.comp_apply,
      radial,ha.deriv]
    rfl
  right x _ v := by
    have h : DifferentiableAt ℝ D.val x.1 := D.smooth.differentiable one_ne_zero _
    rw [fderiv_comp x h differentiableAt_fst,fderiv_fst,
      ContinuousLinearMap.comp_apply,right_direction L D x.1 v.1 v.2]
    exact (D.logR x.1 v.1).2
  shift x _ := ha.shift x.2
  rotate x _ w := by
    rw [rotation_conj T.ρ T.Φ T.read T.read_apply T.stable]
    change T.Φ w * T.ρ (D.f x.1) = T.ρ (D.f x.1) * _
    rw [← mul_assoc,← mul_assoc,← map_mul,mul_inv_cancel,map_one,one_mul]

end Frame
end BMSZ.Analysis.Polar.Tangent
