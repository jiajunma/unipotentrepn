import CombUnipotent.Analysis.IntegralFockSmooth
import CombUnipotent.Analysis.IntegralTenIrreducible

/-! # The compact finite and graded image theorems for the full lift -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Analytic
open Symplectic Heisenberg MeasureTheory QuotientDual Module
open scoped Classical

variable {l : ℕ} {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {V W X ι J K L N D I : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Fintype D] [Fintype I] [Group K] [Group L]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  {A : Heisenberg.Oscillator (G × H) l} {r : H →* (X →L[ℂ] X)}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)] [Fintype ι]
  {a : K → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) N a}
  {P : Paths V H D} {i : K →* H} {j : L →* G} {P' : Paths W G I}
  {F : Layers V X} {B : Joint F ι J K} {hF : Layers.Good P i r F}
  {φ : Pol ι →ₗ[ℂ] Model l} {τ : L → N} {R : Representation hF B b}

attribute [local instance] Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

/-- Tests on the original oscillator and the original source.
All derivatives are taken before forming either quotient. -/
structure Match (A : Heisenberg.Oscillator (G × H) l) (R : Representation hF B b)
    (P' : Paths W G I) (j : L →* G) (τ : L → N) (φ : Pol ι →ₗ[ℂ] Model l) : Prop where
  dense : DenseRange φ
  src : SourceMatch A r φ B i
  compact : ∀ l p, φ (b.move (τ l) p) = (Symplectic.target A).act (j l) (φ p)
  smooth : SmoothAlong P' (Symplectic.target A).act
  deriv : ∀ u p (T : Model l →L[ℂ] ℂ),
    T (φ ((R.tgtTail u).op (creation u) p)) =
      ∑ k, P'.coeff u k * _root_.deriv
        (fun t : ℝ ↦ T ((Symplectic.target A).act (P'.line k t) (φ p))) 0

variable (m : Match A R P' j τ φ)

theorem Match.target_lie (m : Match A R P' j τ φ)
    (C : Differential P' (Symplectic.target A).act) (u) (p) :
    φ ((R.tgtTail u).op (creation u) p) = C.act u (φ p) := by
  have := separating (X := Model l)
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro T
  rw [m.deriv,Differential.act_apply,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul,smul_eq_mul,(C.deriv k _ T).deriv]

variable [TopologicalSpace L] [IsTopologicalGroup L] [CompactSpace L]
  [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L]
  {dl : Measure L} [IsFiniteMeasure dl]
  [dl.IsMulRightInvariant] [dl.IsOpenPosMeasure] [dl.IsInvInvariant]
  [PolynormableSpace ℂ X] [FirstCountableTopology X]
  (α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)) (β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V))
  (hα : algebraMap (Poly V) (Pol ι) = pullback α β)
  (hβ : algebraMap (Poly W) (Pol ι) = pullback β α)

include dl m in
theorem Match.graded (hj : Continuous j) (hX : Dense (alg F : Set X))
    (hd : IrreducibleMultiplicity j (full A r))
    (hg : Module.Finite (Poly W) (R.layers α β hβ).Gr) :
    ∃ (T : Layers W (CompletedTensor X (Model l) ⧸ Positive.Target.rel r (Symplectic.source A))) (hT : Layers.Good P' j (full A r) T)
      (p : (R.layers α β hβ).Gr →ₗ[Poly W] T.Gr),
      Function.Surjective p ∧ ∀ l x, p (R.action α β hα hβ (τ l) x) = hT.compact l (p x) := by
  have hc := full_strong r A hj
  have hc' (x) : Continuous fun k ↦ full A r (j k)⁻¹ x := by
    simpa only [Function.comp_def,map_inv] using (hc x).comp continuous_inv
  have hclosed : IsClosed (Positive.Target.rel r (Symplectic.source A) : Set (CompletedTensor X (Model l))) :=
    StarExact.relations_closed _
  have hcpl : @CompleteSpace (CompletedTensor X (Model l) ⧸ Positive.Target.rel r (Symplectic.source A)) (IsTopologicalAddGroup.rightUniformSpace _) :=
    QuotientAddGroup.completeSpace_right _ (Positive.Target.rel r (Symplectic.source A)).toAddSubgroup
  have := baire_of_complete hcpl
  have ha := InductionStep.admissible (X := CompletedTensor X (Model l) ⧸ Positive.Target.rel r (Symplectic.source A)) (dk := dl) (i := j) (t := full A r) hcpl hc' hd
  have rel := SourceMatch.relations A r φ m.src R.move
  have hdense := Analytic.dense A r φ rel m.dense hX
  obtain ⟨U,C,hC⟩ := full_derivatives A r m.smooth
  refine Relations.filtered (Y := CompletedTensor X (Model l) ⧸ Positive.Target.rel r (Symplectic.source A)) (t := full A r) (j := j) rel R α β hα hβ C τ hc ha hg hdense ?_ ?_
  · intro k p x
    change pure A r (φ (b.move (τ k) p)) x.val = full A r (j k) (pure A r (φ p) x.val)
    rw [m.compact,target_eq]
  intro u p x
  change pure A r (φ ((R.tgtTail u).op (creation u) p)) x.val = C.act u (pure A r (φ p) x.val)
  rw [m.target_lie U,hC]

end BMSZ.Analysis.SectionTen.Moment.Fock.Analytic
