import CombUnipotent.Analysis.IntegralFockHamiltonian

/-! # Directional derivatives of the two signed quadratic moment pullbacks -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock
open Module MvPolynomial Finset
open scoped Classical TensorProduct

variable {ι : Type*}

open BMSZ.ClassicalSpace
open Complex (I)
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}

variable [Fintype ι]

theorem partial_derivative (p : Pol ι) (z : ι → ℂ) (i : ι) :
    HasDerivAt (fun t : ℂ ↦ eval (z + t • Pi.basisFun ℂ ι i) p)
      (eval z (pderiv i p)) 0 := by
  have hx (j : ι) :
      HasDerivAt (fun t : ℂ ↦ eval (z + t • Pi.basisFun ℂ ι i) (X j))
        (eval z (pderiv i (X j))) 0 := by
    simp only [eval_X,Pi.add_apply,Pi.smul_apply,smul_eq_mul,pderiv_X,Pi.basisFun_apply,
      Pi.single_apply,apply_ite,map_one,map_zero]
    split
    · simpa using (hasDerivAt_id' (0:ℂ)).const_add (z j)
    · simp; exact hasDerivAt_const _ _
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C,pderiv_C,map_zero]; exact hasDerivAt_const _ _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p j hp =>
    simp only [map_mul,pderiv_mul,map_add]
    simpa only [zero_smul,add_zero,Pi.mul_def] using hp.mul (hx j)

variable [FiniteDimensional ℂ W] {X₀ : Module.End ℂ W} {Y : Module.End ℂ V}

def Principal (Q : ClassicalSpace V) (P : ClassicalSpace W)
    (β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V))
    (X₀ : Module.End ℂ W) (Y : Module.End ℂ V) (q : Pol ι) : Prop :=
  ∀ z, eval z q = -P.d * P.homB Q (β z) (lie X₀ Y (β z))

theorem Principal.deriv {q : Pol ι} (h : Principal Q P β X₀ Y q) (hd : P.IsHoweDual Q)
    (hx : X₀ ∈ P.p) (hy : Y ∈ Q.p) (z : ι → ℂ) (i : ι) :
    eval z (pderiv i q) =
      -2 * P.d * P.homB Q (β z) (lie X₀ Y (β (Pi.basisFun ℂ ι i))) := by
  apply (partial_derivative q z i).unique
  let f := β z
  let w := β (Pi.basisFun ℂ ι i)
  let A := P.homB Q f (lie X₀ Y f)
  let B := P.homB Q f (lie X₀ Y w)
  let C := P.homB Q w (lie X₀ Y w)
  have he (t : ℂ) :
      eval (z + t • Pi.basisFun ℂ ι i) q = -P.d * (A + t*B + t*(B+t*C)) := by
    rw [h]
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    rw [lie_symmetric hd hx hy (β (Pi.basisFun ℂ ι i)) (β z)]
  simp only [he]
  have ht := hasDerivAt_id' (0:ℂ)
  have hh := (((ht.mul_const B).const_add A).add
    (ht.mul ((ht.mul_const C).const_add B))).const_mul (-P.d)
  change HasDerivAt _ (-2 * P.d * B) _
  convert hh using 1
  ring

namespace Chart
variable [FiniteDimensional ℂ V] (C : Chart P Q α β)

include C

theorem src_principal [Algebra (Poly V) (Pol ι)]
    (hα : algebraMap (Poly V) (Pol ι) = pullback α β) (u : Coordinate V) :
    Principal Q P β 0 (traceDirection Q u).val (-creation u) := by
  intro z
  rw [map_neg,creation,hα]
  change -eval z (aeval (quadratic α β) (MvPolynomial.X u)) = _
  rw [aeval_X,← aeval_eq_eval,quadratic_eval,C.adj,hamiltonian,
    trace_direction Q u (P.momentRight_mem_p Q C.dual _ (C.polarized z)),
    LinearMap.zero_comp,map_zero,sub_zero,← mul_assoc,neg_mul,P.d_sq,neg_one_mul]
  rfl

theorem tgt_principal [Algebra (Poly W) (Pol ι)]
    (hβ : algebraMap (Poly W) (Pol ι) = pullback β α) (u : Coordinate W) :
    Principal Q P β (traceDirection P u).val 0 (creation u) := by
  intro z
  rw [C.eval_creation hβ,hamiltonian,trace_direction P u (P.momentLeft_mem_p Q C.dual _ (C.polarized z)),
    LinearMap.zero_comp,map_zero,zero_sub,← mul_assoc,neg_mul,P.d_sq,neg_one_mul,neg_neg]

end Chart
end BMSZ.Analysis.SectionTen.Moment.Fock
