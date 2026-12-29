import CombUnipotent.Howe.PolynomialVelocity
import CombUnipotent.Howe.VacuumScalar

/-!
# Algebraic differentiation of the polynomial oscillator

The same lifted curve works for every vector and every linear
functional. Multiplication by each coordinate can be written as
one creation operator. Differentiate its translate by the product
rule and use the infinitesimal covariance on the same polynomial.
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

open ClassicalSpace.PolarOrbit.Infinitesimal MvPolynomial
namespace Model
variable (Z : Model s t α β b)

def polynomialOp (k : H) : Module.End ℂ (Pol ι) :=
  coeffOp (of_pullback α β Z.src) (b.move k)

theorem move_op (k : H) (f : W →ₗ[ℂ] V) (p : Pol ι) :
    Z.polynomialOp k (Z.oscillator.op f p) =
      Z.oscillator.op (howeAction (t.rep k,1) f) (Z.polynomialOp k p) := by
  obtain ⟨q,hq,h⟩ := Z.actions.target k
  have e := Z.oscillator.action (A := Z.polynomialOp k) (c := t.vacuum k) (q := q) h
    (g := howeAction (t.rep k,1))
    (fun z ↦ by
      rw [hq,map_inv]
      ext x
      exact congrArg (β z) ((t.rep k).apply_symm_apply x))
    Z.chart.dual Z.onto
    (fun x ↦ (P.howeAction_mem_polarization_iff Q (t.compact k) Q.complexK.one_mem x).mpr)
    (fun x ↦ (P.howeAction_mem_creation_iff Q (t.compact k) Q.complexK.one_mem x).mpr)
    (P.homB_howeAction Q (t.compact k).1 Q.isometryGroup.one_mem) f
  exact DFunLike.congr_fun e p

theorem move_constant (k : H) (r : ℂ) : Z.polynomialOp k (C r) = t.vacuum k • (C r : Pol ι) := by
  obtain ⟨q,hq,h⟩ := Z.actions.target k
  change b.move k _ = _
  apply MvPolynomial.funext
  intro z
  rw [h,← C_mul',map_mul,eval_C,eval_C,eval_C]

theorem lie_constant (A : P.g) (r : ℂ) :
    Z.omegaLeft A (C r) = r • Z.omegaLeft A 1 := by
  rw [← map_smul,← C_mul',mul_one]

variable {A : P.k} {c : ℂ → H} (hc : Curve t 0 A.val c)

include hc in
theorem move_step {p : Pol ι}
    (hp : ∀ L : Dual ℂ (Pol ι),
      HasDerivAt (fun z ↦ L (Z.polynomialOp (c z) p)) (L (Z.omegaLeft (compactAxis A) p)) 0)
    (f : W →ₗ[ℂ] V) (L : Dual ℂ (Pol ι)) :
    HasDerivAt (fun z ↦ L (Z.polynomialOp (c z) (Z.oscillator.op f p)))
      (L (Z.omegaLeft (compactAxis A) (Z.oscillator.op f p))) 0 := by
  have d := finite_product_rule Z.oscillator.op (target_velocity hc f) hp L
  have e : Z.polynomialOp 1 p = p := Z.move_one p
  have h : howeAction ((1 : W ≃ₗ[ℂ] W),(1 : V ≃ₗ[ℂ] V)) f = f := rfl
  have ht : Z.omegaLeft (compactAxis A) (Z.oscillator.op f p) =
      Z.oscillator.op (Fock.lie A.val 0 f) p +
        Z.oscillator.op f (Z.omegaLeft (compactAxis A) p) :=
    sub_eq_iff_eq_add.mp (Z.oscillator.derived_covariance Z.chart.dual Z.onto
      (compactAxis A).prop Q.g.zero_mem f p)
  simp_rw [Z.move_op]
  rw [ht]
  rw [hc.origin,e,map_one,h] at d
  exact d

include hc in
theorem move_derivative (hv : UnitDerivative (fun z ↦ t.vacuum (c z))
      ((((Q.gradingSignature.2 : ℂ) - Q.gradingSignature.1) *
        LinearMap.trace ℂ _ (P.positiveAction A)) / 2))
    (p : Pol ι) (L : Dual ℂ (Pol ι)) :
    HasDerivAt (fun z ↦ L (Z.polynomialOp (c z) p)) (L (Z.omegaLeft (compactAxis A) p)) 0 := by
  induction p using MvPolynomial.induction_on generalizing L with
  | C r =>
    simp only [move_constant,map_smul,smul_eq_mul,lie_constant,omega_scalar]
    have h := hv.derivative.mul_const (L (C r))
    have he : L (C r) = r * L 1 := by rw [← smul_eq_mul,← map_smul,← C_mul',mul_one]
    convert h using 1
    rw [he]
    ring
  | add p q hp hq =>
    simp only [map_add]
    exact (hp L).add (hq L)
  | mul_X p i hp =>
    obtain ⟨f,_,hf⟩ := Z.oscillator.coordinate Z.chart.polarized Z.chart.dual
      (LinearMap.ker_eq_bot.mpr Z.chart.injective) i
    rw [← hf]
    exact Z.move_step hc hp f L

end Model
end BMSZ.AC
