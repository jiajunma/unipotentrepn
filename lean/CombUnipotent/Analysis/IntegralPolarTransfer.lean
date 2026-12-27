import CombUnipotent.Analysis.IntegralPolarPair

/-! # Moving a source polynomial across the tensor symbol, with variable coefficients -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Regular
open Module MvPolynomial
open scoped Classical TensorProduct

variable {ι M N P : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup P] [Module ℂ P]

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Algebra (Poly V) (MvPolynomial ι ℂ)] [Algebra (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)] [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)]
  [Module (Poly V) M] [IsScalarTower ℂ (Poly V) M] {x : Module.End ℂ W}

variable [Fintype ι] {z : ι → ℂ} {Z : Set (ι → ℂ)}
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}

open TensorProduct

def difference (M : Type*) [AddCommGroup M] [Module ℂ M] [Module (Poly V) M]
    [IsScalarTower ℂ (Poly V) M] (y : Module.End ℂ V) : Poly V →ₗ[ℂ] M →ₗ[ℂ] M :=
  LinearMap.mk₂ ℂ (fun p m ↦ p • m - ev y p • m)
    (by intro a b m; rw [map_add,add_smul,add_smul,add_sub_add_comm])
    (by
      intro c p m
      have he : ev y (c • p) = c * ev y p := by
        rw [← Jacobian.Cmul,map_mul]; exact congrArg (· * ev y p) (eval_C c)
      rw [he,smul_assoc,mul_smul,smul_sub])
    (by intro p a b; rw [smul_add,smul_add,add_sub_add_comm])
    (by intro c p m; rw [smul_sub,smul_comm c p,smul_comm c (ev y p)])

theorem difference_eval (y : Module.End ℂ V) (p : Poly V) (m : M) :
    difference M y p m = p • m - ev y p • m := rfl

theorem transfer_pure (hα : algebraMap (Poly V) (MvPolynomial ι ℂ) = pullback α β)
    (p : Poly V) (m : M) :
    Presents (purePair (Poly V) M x)
      (fun z ↦ difference M ((β z).comp (α z)) p m) 0 := by
  have h := (Presents.pure (η := purePair (Poly V) M x) (1 : MvPolynomial ι ℂ) (p • m)).sub
    (.pure (pullback α β p) m)
  have he : purePair (Poly V) M x (1 : MvPolynomial ι ℂ) (p • m) =
      purePair (Poly V) M x (pullback α β p) m := by
    rw [purePair_apply,purePair_apply,← smul_tmul,Algebra.smul_def,mul_one,hα]
  have ht (z) : eval z (pullback α β p) = ev ((β z).comp (α z)) p := by
    rw [← aeval_eq_eval,pullback_eval]
  simpa only [difference_eval,map_one,one_smul,ht,he,sub_self] using h

theorem transfer_local (hα : algebraMap (Poly V) (MvPolynomial ι ℂ) = pullback α β)
    {r : (ι → ℂ) → Poly V} {F : (ι → ℂ) → M} (hr : Local Z z r) (hF : Local Z z F)
    (hv : ∀ y ∈ Z, ev ((β y).comp (α y)) (r y) = 0) :
    Relation (purePair (Poly V) M x) Z z (fun y ↦ r y • F y) := by
  have he := variable_relation (purePair_balanced (x := x))
    (fun y ↦ difference M ((β y).comp (α y))) (transfer_pure hα) hr hF
  apply he.congr
  intro y hy
  rw [difference_eval,hv y hy,zero_smul,sub_zero]

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Regular
