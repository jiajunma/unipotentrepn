import CombUnipotent.Howe.NativeProjections
import CombUnipotent.Howe.StepRestriction
import CombUnipotent.AC.QuotientBound

/-!
# The cycle comparison for the two projections of JAMS (10.2)

The geometric map is chosen before the input, pairing and integral.
The source and all five target filtrations may be chosen independently.
The last two filtrations measure the actual kernels of the two arrows.
-/

noncomputable section
namespace BMSZ.AC.Bundles
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open Homogeneous hiding Poly
open Analysis.SectionTen Analysis.SectionTen.InductionStep ClassicalGroup
open Analysis.Symplectic Analysis.Heisenberg Analysis.QuotientDual
open Analysis MeasureTheory BMSZ.Howe.SmoothTower
open Theory Theory.GoodTower Theory.InducedUnitary
open Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.RootDensity Fock
open scoped Classical Fibres TensorProduct
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul

variable {S A : ClassicalGroup} {ι : Type} [Fintype ι]
  [Algebra (Poly A.V) (Pol ι)] [Algebra (Poly S.V) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (A.V →ₗ[ℂ] S.V)} {β : (ι → ℂ) →ₗ[ℂ] (S.V →ₗ[ℂ] A.V)}
  {a : ClassicalLift.Points A → Pol ι → Pol ι}
  {b : TargetMove (Poly A.V) (Poly S.V) (ClassicalLift.Points S) a}
  (P : SchrödingerPair S A)
  (Z : AC.Model (ClassicalLift.source S A) (ClassicalLift.target S A) α β b)
  (hs : ClassicalCover (ClassicalLift.source S A))
  (ht : ClassicalCover (ClassicalLift.target S A))
  {xs : DualPart}
  [SMulCommClass (Poly A.V) (Poly S.V) (Pol ι)] [IsScalarTower ℂ (Poly A.V) (Pol ι)]
  [IsScalarTower ℂ (Poly S.V) (Pol ι)] [SMulCommClass (Poly A.V) ℂ (Pol ι)]

/-- The specified open map on the completed quotient is restricted to the
compact-finite vectors. Both arrows retain their formulas on pure classes. -/
def Projected (xs : DualPart)
    (L : GroupOf (ClassicalLift.source S A) (DualPart.momentDescent xs (finrank ℂ A.V)) →ₗ[ℂ]
      GroupOf (dualCover (ClassicalLift.target S A)) xs)
    {B : Action A.G} {dg : Measure A.G} [dg.IsHaarMeasure] (D : IntegralModel P B dg)
    {X : Type} [AddCommGroup X] [Module ℂ X]
    (M : HC (ClassicalLift.source S A) X) (j : X →ₗ[ℂ] B.V) : Prop :=
  ∃ e : Pol ι ≃ₗ[ℂ] vacuumPart P,
    Z.VacuumMap (Fock.Schrodinger.op P.model.basis) (Analysis.Vacuum.vector P.dim) e ∧
  ∃ T : HC (ClassicalLift.target S A) (Z.Full M), Z.Realizes M T ∧ T.FiniteLength ∧
  ∃ N : HC (ClassicalLift.target S A) (FinitePart S (full P.ω (operators B))),
  ∃ R : HC (ClassicalLift.target S A) (FinitePart S (operators D.left)),
    N.FiniteLength ∧ R.FiniteLength ∧
    RealizesFinite P.target (full P.ω (operators B)) N (FinitePart S (full P.ω (operators B))).subtype ∧
    RealizesFinite P.target (operators D.left) R (FinitePart S (operators D.left)).subtype ∧
  ∃ p : HC.Projection T N, ∃ q : HC.Projection N R,
    (∀ z x, (p.p (Z.q M z x)).val = Analytic.pure P.ω (operators B) (e z).val (j x)) ∧
    (∀ y, (q.p y).val = D.projection y.val) ∧
    (∀ y, y ∈ q.p.ker ↔ y.val ∈ D.projection.ker) ∧
    (∀ z x, (q.p (p.p (Z.q M z x))).val = D.matrix.form.ker.mkQ (pureTensor (j x) (e z).val)) ∧
    (HC.sub p.respects.ker).FiniteLength ∧ (HC.sub q.respects.ker).FiniteLength ∧
    ∀ (F : HC.Filtration M) (U : HC.Filtration T) (C : HC.Filtration N)
      (Y : HC.Filtration R) (K : HC.Filtration (HC.sub p.respects.ker))
      (J : HC.Filtration (HC.sub q.respects.ker)),
      Measurements Z hs ht M T p q F U C Y K J xs L

def GivenMeasurements (xs : DualPart)
    (L : GroupOf (ClassicalLift.source S A) (DualPart.momentDescent xs (finrank ℂ A.V)) →ₗ[ℂ]
      GroupOf (dualCover (ClassicalLift.target S A)) xs) : Prop :=
  ∀ (B : Action A.G) (dg : Measure A.G) [dg.IsHaarMeasure] (D : IntegralModel P B dg)
    (X : Type) [AddCommGroup X] [Module ℂ X] (M : HC (ClassicalLift.source S A) X)
    (j : X →ₗ[ℂ] B.V), RealizesFinite P.source (operators B) M j →
      M.bounded (DualPart.momentDescent xs (finrank ℂ A.V)) → Projected P Z hs ht xs L D M j

theorem analytic_measurements (h : DualPart.RegularDescent xs (finrank ℂ A.V))
    (hx : (shape S.space xs).Nonempty) :
    let ys := DualPart.momentDescent xs (finrank ℂ A.V)
    ∃ L : GroupOf (ClassicalLift.source S A) ys →ₗ[ℂ]
          GroupOf (dualCover (ClassicalLift.target S A)) xs,
      Geometric (ClassicalLift.source S A) (ClassicalLift.target S A) ys xs L hs ht ∧
      GivenMeasurements P Z hs ht xs L ∧
      ∀ (B : Action A.G) (dg : Measure A.G) [dg.IsHaarMeasure] (D : IntegralModel P B dg),
        ∃ M : HC (ClassicalLift.source S A) (FinitePart A (operators B)),
          RealizesFinite P.source (operators B) M (FinitePart A (operators B)).subtype ∧
          M.FiniteLength ∧ (M.bounded ys → Projected P Z hs ht xs L D M (FinitePart A (operators B)).subtype) := by
  have hv := pair_squares P.dual Z.chart.dual
  obtain ⟨L,hL,hm⟩ := quotient_comparison Z hs ht hv h hx
  have hg : GivenMeasurements P Z hs ht xs L := by
    intro B dg _ D X _ _ M j hi hb
    have hl := hi.length D.paired.left
    obtain ⟨T,hr,hT,_,hm'⟩ := hm _ M hl hb
    obtain ⟨e,he,_⟩ := Z.vacuum_coordinates P.model.basis
    have ha := AC.Model.integral_projection he hi hv D.matrix D.paired hr hl
    obtain ⟨N,R,hn,hr',hn',hr'',f,g,hf,ho,hg,hg',hu,hv',hw,hz⟩ :=
      AC.Model.integral_step D ha
    let p : HC.Projection T N := ⟨f,hf,ho⟩
    let q : HC.Projection N R := ⟨g,hg,hg'⟩
    obtain ⟨_,_,hk,hk',he'⟩ := hm' _ _ N R p q
    exact ⟨e,he,T,hr,hT,N,R,hn,hr',hn',hr'',p,q,hu,hv',hw,hz,hk,hk',he'⟩
  refine ⟨L,hL,hg,?_⟩
  intro B dg _ D
  obtain ⟨M,⟨hi,hl⟩,_⟩ := source_coordinates P D.paired.left
  exact ⟨M,hi,hl,hg B dg D _ M _ hi⟩

end BMSZ.AC.Bundles
