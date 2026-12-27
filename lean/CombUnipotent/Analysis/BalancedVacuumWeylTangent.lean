import CombUnipotent.Analysis.BalancedVacuumWeylFrame

/-! # Computing the real phase velocity from the two defining actions -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Complex (I)
open Module ClassicalSpace

variable {l : ℕ} {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {hd : C.IsHoweDual D}
  {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {R : C.MatrixModel G} {S : D.MatrixModel H}
  {p : ℝ → G} {q : ℝ → H} {X : C.k} {Y : D.k}

theorem path_inverse (hp : R.Curve p X) (t : ℝ) : p (-t) = (p t)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← hp.add,neg_add_cancel,hp.zero]

theorem tangent_inverse (hp : R.Curve p X) (x : V) (f : V →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t ↦ f ((R.rep (p t)).val.symm x)) (-f (X.val x)) 0 := by
  have he (t : ℝ) : (R.rep (p t)).val.symm x = (R.rep (p (-t))).val x := by
    rw [path_inverse hp,map_inv]
    rfl
  simp_rw [he]
  have hz := hp.tangent x f
  have hz' : HasDerivAt (fun t ↦ f ((R.rep (p t)).val x)) (f (X.val x)) (-(0:ℝ)) :=
    by rwa [neg_zero]
  simpa only [Function.comp_def,neg_one_smul] using!
    hz'.scomp (h := fun t ↦ -t) 0 (hasDerivAt_id' (0:ℝ)).neg

def pathVelocity (X : C.k) (Y : D.k) (u : V →ₗ[ℂ] W) : V →ₗ[ℂ] W :=
  -(u.comp X.val) + Y.val.comp u

variable [FiniteDimensional ℂ V]

theorem tangent_apply (hd : C.IsHoweDual D) (hp : R.Curve p X) (hq : S.Curve q Y)
    (u : V →ₗ[ℂ] W) (x : V) (f : W →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t ↦ f ((pair hd (R.rep (p t)) (S.rep (q t))).val u x))
      (f (pathVelocity X Y u x)) 0 := by
  let b := Module.finBasis ℂ V
  let v (t : ℝ) := (R.rep (p t)).val.symm x
  let A (t : ℝ) := (S.rep (q t)).val
  have hv : v 0 = x := by simp [v,hp.zero]; rfl
  have hA (y) : A 0 y = y := by simp [A,hq.zero]
  have hs (a : W →ₗ[ℂ] ℂ) (z : V) :
      a (u z) = ∑ i, (b.coord i z) * a (u (b i)) := by
    conv_lhs => rw [← b.sum_repr z]
    simp only [map_sum,map_smul,smul_eq_mul,Module.Basis.coord_apply]
  have h₁ (t) : f ((pair hd (R.rep (p t)) (S.rep (q t))).val u x) =
      ∑ i, (b.coord i (v t)) * f (A t (u (b i))) :=
    hs (f.comp (A t).toLinearMap) (v t)
  have h₂ : f (pathVelocity X Y u x) =
      ∑ i, (-b.coord i (X.val x) * f (A 0 (u (b i))) +
        b.coord i (v 0) * f (Y.val (u (b i)))) := by
    simp only [hA,hv,Finset.sum_add_distrib,neg_mul,Finset.sum_neg_distrib,← hs]
    change f (-(u (X.val x)) + Y.val (u x)) = _
    rw [map_add,map_neg]
    exact congrArg (-f (u (X.val x)) + ·) (hs (f.comp Y.val) x)
  simp_rw [h₁,h₂]
  exact HasDerivAt.fun_sum fun i _ ↦ (tangent_inverse hp x (b.coord i)).mul
    (hq.tangent (u (b i)) f)

private def column (f : V →ₗ[ℂ] ℂ) : W →ₗ[ℂ] (V →ₗ[ℂ] W) where
  toFun := f.smulRight
  map_add' x y := by ext; simp
  map_smul' c x := by ext y; exact smul_comm (f y) c x

theorem tangent_pair (hd : C.IsHoweDual D) (hp : R.Curve p X) (hq : S.Curve q Y)
    (u : V →ₗ[ℂ] W) (f : (V →ₗ[ℂ] W) →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t ↦ f ((pair hd (R.rep (p t)) (S.rep (q t))).val u))
      (f (pathVelocity X Y u)) 0 := by
  let b := Module.finBasis ℂ V
  have he (w : V →ₗ[ℂ] W) : f w = ∑ i, (f.comp (column (b.coord i))) (w (b i)) := by
    have hw : w = ∑ i, column (b.coord i) (w (b i)) := by
      ext x
      rw [LinearMap.sum_apply]
      conv_lhs => rw [← b.sum_repr x]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]; rfl
    conv_lhs => rw [hw,map_sum]
    rfl
  simp_rw [he]
  exact HasDerivAt.fun_sum fun i _ ↦ tangent_apply hd hp hq u _ _

namespace Adapted

variable (F : Adapted (C.howeSpace D hd) l)

def infinitesimal (X : C.k) (Y : D.k) (x : Phase l) (i : Fin l × Bool) : ℂ :=
  F.e.symm (pathVelocity X Y (F.vec x)) i

theorem tangent (hp : R.Curve p X) (hq : S.Curve q Y) (x : Phase l) (i : Fin l × Bool) :
    HasDerivAt (fun t ↦ ((F.act (pair hd (R.rep (p t)) (S.rep (q t))) x i : ℝ) : ℂ))
      (F.infinitesimal X Y x i) 0 := by
  let f := (LinearMap.proj i : CPhase l →ₗ[ℂ] ℂ).comp F.e.symm.toLinearMap
  have h (g : (C.howeSpace D hd).realGroup) :
      ((F.act g x i : ℝ) : ℂ) = f (g.val (F.vec x)) := by
    rw [← F.act_vec]
    change _ = F.e.symm (F.e (inc (F.act g x))) i
    rw [F.e.symm_apply_apply,inc_apply]
  simp_rw [h]
  exact tangent_pair hd hp hq _ _

end Adapted
end BMSZ.Analysis.Symplectic
