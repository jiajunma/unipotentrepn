import CombUnipotent.Analysis.IntegralTenDirections

/-! # Infinitesimal intertwining and the antipode on coinvariants -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

variable {G : Type*} [Group G] {X : Type*} [AddCommGroup X] [Module ℂ X]
  [TopologicalSpace X] {t : G →* (X →L[ℂ] X)} {B : Form X}
variable {R : Type*} [Ring R] [Algebra ℂ R] {d : R →ₐ[ℂ] Module.End ℂ X}
variable {D : Directions G R}
variable {U Y : Type*}
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {r : G →* (U →L[ℂ] U)} {e : R →ₐ[ℂ] Module.End ℂ U}

theorem Compatible.intertwine [SeparatingDual ℂ U]
    (hx : Compatible D t d) (hu : Compatible D r e)
    (q : X →L[ℂ] U) (hq : ∀ g x, q (t g x) = r g (q x)) (a : R) (x : X) :
    q (d a x) = e a (q x) := by
  have ha : a ∈ Algebra.adjoin ℂ D.generators := by rw [D.span]; trivial
  revert x
  refine Algebra.adjoin_induction (motive := fun a _ ↦ ∀ x, q (d a x) = e a (q x))
    ?_ ?_ ?_ ?_ ha
  · intro s hs x
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro L
    have h := hx ⟨s,hs⟩ x (L.comp q)
    simp only [ContinuousLinearMap.comp_apply,hq] at h
    exact h.unique (hu ⟨s,hs⟩ (q x) L)
  · intro z x
    simp only [Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,
      one_apply_eq_self,map_smul,map_one]
  · intro a b _ _ ha hb x
    simp only [map_add,LinearMap.add_apply,ha,hb]
  · intro a b _ _ ha hb x
    simp only [map_mul,mul_apply_eq_comp,ha,hb]

/-- The complex-linear principal antiautomorphism, specified on Lie generators. -/
structure Antipode (D : Directions G R) where
  op : R →ₗ[ℂ] R
  one : op 1 = 1
  product : ∀ a b, op (a*b) = op b * op a
  negative : ∀ s : D.generators, op s = -s.val

/-- Differentiate the source group relation with the inverse on the other
factor. Products are then moved across in reverse order. -/
theorem Compatible.balance [SeparatingDual ℂ Y]
    (hx : Compatible D t d) (hu : Compatible D r e)
    (S : Antipode D) (hi : ∀ s u, D.curve s (-u) = (D.curve s u)⁻¹)
    (B : X →ₗ[ℂ] U →ₗ[ℂ] Y) (hc : Continuous fun z : X × U ↦ B z.1 z.2)
    (hb : ∀ g x y, B (t g x) (r g y) = B x y)
    (a : R) (x : X) (y : U) : B (d a x) y = B x (e (S.op a) y) := by
  have ha : a ∈ Algebra.adjoin ℂ D.generators := by rw [D.span]; trivial
  revert x y
  refine Algebra.adjoin_induction (motive := fun a _ ↦ ∀ x y, B (d a x) y = B x (e (S.op a) y))
    ?_ ?_ ?_ ?_ ha
  · intro s hs x y
    let j : D.generators := ⟨s,hs⟩
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro L
    let f : X →L[ℂ] Y := ⟨B.flip y,hc.comp (continuous_id.prodMk continuous_const)⟩
    let k : U →L[ℂ] Y := ⟨B x,hc.comp (continuous_const.prodMk continuous_id)⟩
    have h (u : ℝ) : f (t (D.curve j u) x) = k (r (D.curve j (-u)) y) := by
      let g := D.curve j u
      rw [hi]
      have hy : r g (r g⁻¹ y) = y := by
        change (r g * r g⁻¹) y = _
        rw [← map_mul,mul_inv_cancel,map_one]; rfl
      exact (congrArg (B (t g x)) hy.symm).trans (hb _ _ _)
    have h₁ := hx j x (L.comp f)
    have h₂ := (hu j y (L.comp k)).scomp_of_eq (0 : ℝ) (hasDerivAt_id' (0 : ℝ)).neg (neg_zero.symm)
    simp only [ContinuousLinearMap.comp_apply,h] at h₁
    simp only [ContinuousLinearMap.comp_apply,Function.comp_def,neg_smul,one_smul] at h₂
    rw [show S.op s = -s from S.negative j,map_neg,LinearMap.neg_apply,map_neg,map_neg]
    exact h₁.unique h₂
  · intro z x y
    simp only [Algebra.algebraMap_eq_smul_one,map_smul,map_one,S.one,LinearMap.smul_apply,
      one_apply_eq_self]
  · intro a b _ _ ha hb x y
    simp only [map_add,LinearMap.add_apply,ha,hb]
  · intro a b _ _ ha hb x y
    simp only [map_mul,S.product,mul_apply_eq_comp,ha,hb]

end InductionStep

end BMSZ.Analysis.SectionTen
