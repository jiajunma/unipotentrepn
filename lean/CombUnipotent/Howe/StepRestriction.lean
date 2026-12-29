import CombUnipotent.Howe.StepModel
import CombUnipotent.Howe.ProjectionToIntegral

/-!
# The fixed integral projection in JAMS (10.2) and Theorem 10.9

Equality on classes of completed tensors determines the continuous arrow.
It also identifies the kernel on compact-finite vectors pointwise.
-/

noncomputable section
namespace BMSZ.AC.Model
open Module Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open Analysis.Symplectic Analysis.Heisenberg Analysis.QuotientDual
open Analysis MeasureTheory ClassicalGroup BMSZ.Howe.SmoothTower
open Theory Theory.GoodTower Theory.InducedUnitary
open Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.RootDensity
open scoped Classical
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul

variable {S A : ClassicalGroup} {P : SchrödingerPair S A} {B : Action A.G}
  {dg : Measure A.G} [dg.IsHaarMeasure] (D : IntegralModel P B dg)

theorem projection_determined
    (f : Analytic.Lift P.ω (operators B) →L[ℂ] D.left.V)
    (hf : ∀ z, f ((differences P.ω (operators B)).mkQ z) = D.matrix.form.ker.mkQ z) :
    f = D.projection := by
  ext y
  obtain ⟨z,rfl⟩ := (differences P.ω (operators B)).mkQ_surjective y
  exact (hf z).trans (D.projection_class z).symm

variable {ι X : Type} [Fintype ι] [AddCommGroup X] [Module ℂ X]
  [Algebra (Poly A.V) (Pol ι)] [Algebra (Poly S.V) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (A.V →ₗ[ℂ] S.V)} {β : (ι → ℂ) →ₗ[ℂ] (S.V →ₗ[ℂ] A.V)}
  {a : ClassicalLift.Points A → Pol ι → Pol ι}
  {b : TargetMove (Poly A.V) (Poly S.V) (ClassicalLift.Points S) a}
  {Z : Model (ClassicalLift.source S A) (ClassicalLift.target S A) α β b}
  {e : Pol ι ≃ₗ[ℂ] vacuumPart P}
  {M : HC (ClassicalLift.source S A) X} {j : X →ₗ[ℂ] B.V}
  {T : HC (ClassicalLift.target S A) (Z.Full M)}

theorem integral_step (h : IntegralProjection P (operators B) Z e M j T D.matrix) :
    ∃ N : HC (ClassicalLift.target S A) (FinitePart S (full P.ω (operators B))),
    ∃ R : HC (ClassicalLift.target S A) (FinitePart S (operators D.left)),
      N.FiniteLength ∧ R.FiniteLength ∧
      RealizesFinite P.target (full P.ω (operators B)) N (FinitePart S (full P.ω (operators B))).subtype ∧
      RealizesFinite P.target (operators D.left) R (FinitePart S (operators D.left)).subtype ∧
      ∃ m : Z.Full M →ₗ[ℂ] FinitePart S (full P.ω (operators B)),
      ∃ n : FinitePart S (full P.ω (operators B)) →ₗ[ℂ] FinitePart S (operators D.left),
        T.Respects N m ∧ Function.Surjective m ∧ N.Respects R n ∧ Function.Surjective n ∧
        (∀ p x, (m (Z.q M p x)).val = Analytic.pure P.ω (operators B) (e p).val (j x)) ∧
        (∀ z, (n z).val = D.projection z.val) ∧
        (∀ z, z ∈ n.ker ↔ z.val ∈ D.projection.ker) ∧
        ∀ p x, (n (m (Z.q M p x))).val = D.matrix.form.ker.mkQ (pureTensor (j x) (e p).val) := by
  obtain ⟨N,R,hn,hr,hi,hj,m,n,hm,ho,hk,hs,hp,hq,f,_,_,hf,_,he⟩ := h
  have H : ∀ z, (n z).val = D.projection z.val :=
    fun z ↦ (he z).trans (DFunLike.congr_fun (projection_determined D f hf) z.val)
  refine ⟨N,R,hn,hr,hi,hj,m,n,hm,ho,hk,hs,hp,H,?_,hq⟩
  intro z
  change n z = 0 ↔ D.projection z.val = 0
  rw [← H]
  exact ⟨fun h ↦ congrArg Subtype.val h,fun h ↦ Subtype.ext h⟩

end BMSZ.AC.Model
