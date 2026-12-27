import CombUnipotent.Analysis.IntegralFockPolynomial
import CombUnipotent.Analysis.IntegralFockNull
import CombUnipotent.Analysis.IntegralFockTopology
import CombUnipotent.Analysis.IntegralFockExtend

/-! # The ring action and the twisted module on the underlying compact matrices -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Regular
open Module MvPolynomial Fock

variable {ι M K : Type*} [AddCommGroup M] [Module ℂ M] [TopologicalSpace K]
  {f : (ι → ℂ) → M} {x : K → ι → ℂ}

theorem Expression.continuous_orbit (hf : Expression f) (hc : ∀ i, Continuous fun k ↦ x k i) :
    FiniteMap fun k ↦ f (x k) := by
  have hp (p : MvPolynomial ι ℂ) : Continuous fun k ↦ eval (x k) p := by
    induction p using MvPolynomial.induction_on with
    | C c => simp only [eval_C]; exact continuous_const
    | add p q hp hq => simp only [map_add]; exact hp.add hq
    | mul_X p i hp => simp only [map_mul,eval_X]; exact hp.mul (hc i)
  induction hf with
  | pure p m =>
    exact ⟨Unit,inferInstance,fun _ ↦ m,fun _ k ↦ eval (x k) p,fun _ ↦ hp p,by simp⟩
  | add _ _ hf hg => exact hf.add hg

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Regular


namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized.PolynomialActions
open Module MvPolynomial BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit Regular
open scoped Classical TensorProduct

variable {V W G H ι : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [Group G] [Group H]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (MvPolynomial ι ℂ)] [Algebra (Poly W) (MvPolynomial ι ℂ)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → MvPolynomial ι ℂ → MvPolynomial ι ℂ}
  {b : TargetMove (Poly V) (Poly W) H a}
  (U : PolynomialActions s t β a b)



def plain (U : PolynomialActions s t β a b) (g : G) : Module.End ℂ (MvPolynomial ι ℂ) where
  toFun := fun p ↦ s.vacuum g⁻¹ • a g p
  map_add' p q := by rw [U.add,smul_add]
  map_smul' c p := by rw [U.linear,smul_comm,RingHom.id_apply]

theorem plain_apply (g : G) (p : MvPolynomial ι ℂ) :
    U.plain g p = s.vacuum g⁻¹ • a g p := rfl

theorem plain_cancel (g : G) (p : MvPolynomial ι ℂ) :
    s.vacuum g • U.plain g p = a g p := by
  rw [plain_apply,smul_smul,← map_mul,mul_inv_cancel,map_one,one_smul]

theorem plain_mul (hi : LinearMap.ker β = ⊥) (g l : G) (p : MvPolynomial ι ℂ) :
    U.plain (g*l) p = U.plain g (U.plain l p) := by
  rw [plain_apply,plain_apply,plain_apply,U.linear,U.mul hi,mul_inv_rev,map_mul,mul_smul,
    smul_comm]

theorem plain_eval (g : G) :
    ∃ q : Module.End ℂ (ι → ℂ), (∀ z, β (q z) = howeAction (1,s.rep g⁻¹) (β z)) ∧
      ∀ z p, eval z (U.plain g p) = eval (q z) p := by
  obtain ⟨q,hq,h⟩ := U.source g
  refine ⟨q,hq,fun z p ↦ ?_⟩
  rw [plain_apply,← C_mul',map_mul,eval_C,h,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]

theorem plain_prod (g : G) (p q : MvPolynomial ι ℂ) :
    U.plain g (p*q) = U.plain g p * U.plain g q := by
  obtain ⟨r,_,h⟩ := U.plain_eval g
  apply MvPolynomial.funext
  intro z
  rw [h,map_mul,map_mul,h,h]

theorem plain_degree [Fintype ι] (g : G) : Fock.Degree (U.plain g) := by
  obtain ⟨q,_,h⟩ := U.plain_eval g
  exact Fock.degree_of_pull (c := 1) (q := q) (fun z p ↦ by rw [h,one_mul])

theorem plain_polynomial [FiniteDimensional ℂ V] [Fintype ι]
    (hi : LinearMap.ker β = ⊥) (p : MvPolynomial ι ℂ) :
    ∃ F, Expression F ∧ ∀ g, F (Infinitesimal.point (s.rep g).toLinearMap) = U.plain g p := by
  obtain ⟨F,hF,h⟩ := U.polynomial hi p
  refine ⟨F,hF,fun g ↦ ?_⟩
  rw [plain_apply,h,smul_smul,← map_mul,inv_mul_cancel,map_one,one_smul]

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized.PolynomialActions
