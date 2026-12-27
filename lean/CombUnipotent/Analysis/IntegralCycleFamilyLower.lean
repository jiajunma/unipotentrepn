import CombUnipotent.Analysis.IntegralCycleFamilyNative

/-! # The smaller moment presentation of any quotient of the polynomial lift -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

open scoped TensorProduct
namespace Lower

variable {V W ι G M X : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  [Algebra (Poly V) (MvPolynomial ι ℂ)] [Algebra (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)]
  [AddCommGroup M] [Module ℂ M] [Module (Poly V) M] [IsScalarTower ℂ (Poly V) M]
  [AddCommGroup X] [Module ℂ X] [Module (Poly W) X] [IsScalarTower ℂ (Poly W) X]
  {a : G → MvPolynomial ι ℂ → MvPolynomial ι ℂ} {u : G → M →+ M}
  (p : Moment.Theta (Poly V) (Poly W) a u →ₗ[Poly W] X)

/-- Evaluation of the whole polynomial algebra on the actual joint space. -/
def evaluate (ι : Type) : MvPolynomial ι ℂ →ₗ[ℂ] ((ι → ℂ) → ℂ) :=
  LinearMap.pi fun z ↦ (MvPolynomial.aeval z).toLinearMap

theorem faithful : Function.Injective (evaluate ι) := by
  intro f g h
  apply MvPolynomial.funext
  intro z
  rw [← MvPolynomial.aeval_eq_eval]
  exact congrFun h z

/-- Forget the balancing over the first moment map and the compact
coinvariant relations. Both operations are quotients. -/
def projection : MvPolynomial ι ℂ ⊗[ℂ] M →ₗ[ℂ] X :=
  ((p.comp (Moment.diagonal (Poly V) (Poly W) a u).mkQ).restrictScalars ℂ).comp
    (TensorProduct.mapOfCompatibleSMul (Poly V) ℂ ℂ _ _)

theorem onto (hp : Function.Surjective p) : Function.Surjective (projection p) :=
  (hp.comp (Moment.diagonal (Poly V) (Poly W) a u).mkQ_surjective).comp
    (TensorProduct.mapOfCompatibleSMul_surjective (Poly V) ℂ ℂ _ _)

theorem graded [Fintype ι] {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)}
    {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
    (hβ : algebraMap (Poly W) (MvPolynomial ι ℂ) = pullback β α)
    (hp : Function.Surjective p) :
    Moment.Graded (⇑β) (⇑α) (evaluate ι) (projection p) where
  functions := faithful
  pull F c z := by
    change MvPolynomial.aeval z (F • c) = _ * MvPolynomial.aeval z c
    rw [Algebra.smul_def,hβ,map_mul,pullback_eval]
  onto := onto p hp
  act F c x := by
    let q := p.comp (Moment.diagonal (Poly V) (Poly W) a u).mkQ
    change q ((F • c) ⊗ₜ[Poly V] x) = F • q (c ⊗ₜ[Poly V] x)
    rw [← TensorProduct.smul_tmul',map_smul]

end Lower

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
