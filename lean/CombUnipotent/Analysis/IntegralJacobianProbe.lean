import CombUnipotent.Analysis.IntegralJacobianEuler

/-! # First-order probes by the dual of the conormal quotient -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Jacobian
open Module LinearMap MvPolynomial

variable {ι : Type*} {I : Ideal (MvPolynomial ι ℂ)} {x : ι → ℂ}

abbrev maxAt (x : ι → ℂ) := RingHom.ker (eval x)

def ann (I : Ideal (MvPolynomial ι ℂ)) (x : ι → ℂ) :
    Submodule ℂ (Module.Dual ℂ (MvPolynomial ι ℂ)) :=
  ((I ⊔ maxAt x ^ 2 : Ideal (MvPolynomial ι ℂ)).restrictScalars ℂ).dualAnnihilator

theorem ann_iff {L : Module.Dual ℂ (MvPolynomial ι ℂ)} :
    L ∈ ann I x ↔ ∀ f ∈ I ⊔ maxAt x ^ 2, L f = 0 := by
  rw [ann,Submodule.mem_dualAnnihilator]
  rfl

theorem ann_separate {f : MvPolynomial ι ℂ}
    (h : ∀ L ∈ ann I x, L f = 0) : f ∈ I ⊔ maxAt x ^ 2 := by
  let J := (I ⊔ maxAt x ^ 2 : Ideal (MvPolynomial ι ℂ)).restrictScalars ℂ
  apply (Submodule.Quotient.mk_eq_zero J).mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro L
  apply h (L.comp J.mkQ)
  apply ann_iff.mpr
  intro g hg
  rw [LinearMap.comp_apply,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero J).mpr hg,map_zero]

def offset (x : ι → ℂ) (f : MvPolynomial ι ℂ) : MvPolynomial ι ℂ :=
  f - C (eval x f)

theorem offset_mem (x : ι → ℂ) (f : MvPolynomial ι ℂ) : offset x f ∈ maxAt x :=
  RingHom.mem_ker.mpr (by rw [offset,map_sub,eval_C,sub_self])

theorem offset_X (x : ι → ℂ) (i : ι) : offset x (X i) = X i - C (x i) := by
  rw [offset,eval_X]

theorem offset_zero {f : MvPolynomial ι ℂ} (hf : f ∈ maxAt x) : offset x f = f := by
  rw [offset,RingHom.mem_ker.mp hf,map_zero,sub_zero]

theorem Cmul (c : ℂ) (f : MvPolynomial ι ℂ) : C c * f = c • f := by
  rw [Algebra.smul_def]
  rfl

theorem first_order {L : Module.Dual ℂ (MvPolynomial ι ℂ)} (hL : L ∈ ann I x)
    {f : MvPolynomial ι ℂ} (hf : f ∈ maxAt x) (g : MvPolynomial ι ℂ) :
    L (f*g) = eval x g * L f := by
  have hh : f * offset x g ∈ maxAt x ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul hf (offset_mem x g)
  have he := ann_iff.mp hL _ (Ideal.mem_sup_right hh)
  rwa [offset,mul_sub,mul_comm f (C _),Cmul,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at he

theorem leibniz {L : Module.Dual ℂ (MvPolynomial ι ℂ)} (hL : L ∈ ann I x)
    (f g : MvPolynomial ι ℂ) :
    L (offset x (f*g)) = eval x f * L (offset x g) + eval x g * L (offset x f) := by
  rw [← first_order hL (offset_mem x f),← smul_eq_mul (eval x f),← map_smul L,← map_add]
  congr 1
  rw [← Cmul,offset,offset,offset,map_mul,map_mul]
  ring

def coords (x : ι → ℂ) : Module.Dual ℂ (MvPolynomial ι ℂ) →ₗ[ℂ] (ι → ℂ) :=
  { toFun := fun L i ↦ L (offset x (X i)), map_add' := by intros; rfl, map_smul' := by intros; rfl }

/-- Every tangent vector at the specified point extends to a global vector
field preserving the defining ideal. -/
def Lifts (I : Ideal (MvPolynomial ι ℂ)) (x : ι → ℂ) : Prop :=
  ∀ L ∈ ann I x, ∃ D : Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ),
    Stable I D ∧ ∀ i, eval x (D (X i)) = L (offset x (X i))

end BMSZ.Analysis.SectionTen.Moment.Jacobian
