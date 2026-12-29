import CombUnipotent.Howe.PolynomialLaws
import CombUnipotent.AC.Annihilator
import CombUnipotent.Analysis.IntegralFockPolynomial

/-!
# Polynomial matrix coefficients in the target variable

The adjoint chart interchanges the two matrix actions. This permits
use of the same polynomial variable calculation as for the source.
Twisting once more by the vacuum character leaves only its square,
including on a double cover with a nontrivial central involution.
-/

noncomputable section
namespace BMSZ.AC

open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}

open OrbitFibre.Regular MvPolynomial

namespace Model
variable (Z : Model s t α β b) (M : HC s X)

include Z in
theorem adjoint_injective : LinearMap.ker α = ⊥ := by
  apply LinearMap.ker_eq_bot.mpr
  intro x y he
  apply Z.chart.injective
  rw [Z.chart.adj,Z.chart.adj] at he
  have h := congrArg (Q.bilAdjoint P) he
  rwa [P.bilAdjoint_bilAdjoint Q Z.chart.dual,P.bilAdjoint_bilAdjoint Q Z.chart.dual,neg_inj] at h

include Z in
theorem move_polynomial (p : Pol ι) :
    ∃ F, Expression F ∧ ∀ k, b.move k p = t.vacuum k • F (Infinitesimal.point (t.rep k).toLinearMap) := by
  choose q hq hh using Z.actions.target
  have hl (k : H) (z) : α (q k z) = howeAction (1,t.rep k⁻¹) (α z) := by
    rw [Z.chart.adj,hq,Z.chart.adj,
      P.bilAdjoint_howeAction Q (t.compact k⁻¹).1 Q.isometryGroup.one_mem]
  have he (r : Pol ι) :
      ∃ F, Expression F ∧ ∀ k, F (Infinitesimal.point (t.rep k).toLinearMap) =
        aeval (variablePull (q k)) r := by
    induction r using MvPolynomial.induction_on with
    | C c => exact ⟨_,Expression.constant (C c),fun _ ↦ (aeval_C _ _).symm⟩
    | add r v hr hv =>
      obtain ⟨f,hf,hf'⟩ := hr
      obtain ⟨w,hw,hw'⟩ := hv
      exact ⟨_,hf.add hw,fun k ↦ by simp only [map_add,hf',hw']⟩
    | mul_X r i hr =>
      obtain ⟨f,hf,hf'⟩ := hr
      obtain ⟨v,hv,hv'⟩ := PolynomialActions.variable_expr (s := t) Z.adjoint_injective q hl i
      refine ⟨_,Expression.pair (LinearMap.mul ℂ _) hf hv,fun k ↦ ?_⟩
      rw [map_mul,aeval_X,← hf',← hv']
      rfl
  obtain ⟨f,hf,hf'⟩ := he p
  exact ⟨f,hf,fun k ↦ by rw [pull_formula (hh k),hf',C_mul']⟩

theorem full_polynomial (w : Z.Full M) :
    ∃ F, Expression F ∧ ∀ k,
      Z.K M k w = t.vacuum k • F (Infinitesimal.point (t.rep k).toLinearMap) := by
  obtain ⟨y,rfl⟩ := (Z.relations M).mkQ_surjective w
  induction y using TensorProduct.inductionOn with
  | tmul p x =>
    obtain ⟨f,hf,h⟩ := Z.move_polynomial p
    refine ⟨_,hf.post ((Z.q M).flip x),fun k ↦ ?_⟩
    change Z.K M k (Z.q M p x) = t.vacuum k • Z.q M (f _) x
    rw [K_class,h,map_smul,LinearMap.smul_apply]
  | add u v hu hv =>
    obtain ⟨f,hf,hf'⟩ := hu
    obtain ⟨g,hg,hg'⟩ := hv
    exact ⟨_,hf.add hg,fun k ↦ by rw [map_add,map_add,hf',hg',smul_add]⟩

theorem full_rational (ht : ClassicalCover t) : Rational t (Z.K M) := by
  intro w
  obtain ⟨f,hf,h⟩ := Z.full_polynomial M w
  obtain ⟨p,hp⟩ := ht.square
  have hs : Scalar (fun z ↦ MvPolynomial.eval z p) := ⟨p,fun _ ↦ rfl⟩
  refine ⟨_,_,Expression.smul hs hf,Expression.constant 0,fun k ↦ ?_⟩
  change t.vacuum k • Z.K M k w =
    ev (t.rep k).toLinearMap p • f (Infinitesimal.point (t.rep k).toLinearMap) + t.vacuum k • 0
  rw [h,hp,smul_smul,pow_two,smul_zero,add_zero]

end Model
end BMSZ.AC
