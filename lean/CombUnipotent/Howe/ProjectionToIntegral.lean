import CombUnipotent.Howe.FiniteProjection
import CombUnipotent.Howe.ProjectionToSmooth

/-!
# The two quotient maps in JAMS (10.2)

The second arrow restricts the canonical continuous projection to
compact-finite vectors. The formula for the composite refers to the
left radical of the very same matrix integral.
-/

noncomputable section
namespace BMSZ.AC.Model
open Module Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open Analysis.Symplectic Analysis.Heisenberg Fock.Schrodinger
open Analysis.StarExact.Decay Analysis.QuotientDual
open ClassicalSpace ClassicalSpace.PolarOrbit
open Cycle.Stabilizer.SquareRoot ClassicalGroup
open scoped TensorProduct

variable {S A : ClassicalGroup} {E F X Y : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

variable {P : SchrödingerPair S A} {ι : Type} [Fintype ι]
  [Algebra (Poly A.V) (Pol ι)] [Algebra (Poly S.V) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (A.V →ₗ[ℂ] S.V)} {β : (ι → ℂ) →ₗ[ℂ] (S.V →ₗ[ℂ] A.V)}
  {a : ClassicalLift.Points A → Pol ι → Pol ι}
  {b : TargetMove (Poly A.V) (Poly S.V) (ClassicalLift.Points S) a}
  {Z : Model (ClassicalLift.source S A) (ClassicalLift.target S A) α β b}
  {e : Pol ι ≃ₗ[ℂ] vacuumPart P}
  {π : A.G →* (E →L[ℂ] E)}
  {M : HC (ClassicalLift.source S A) X} {j : X →ₗ[ℂ] E}

variable (he : Z.VacuumMap (Fock.Schrodinger.op P.model.basis) (Analysis.Vacuum.vector P.dim) e)
  (hx : RealizesFinite P.source π M j)
  (hv : Cycle.Stabilizer.VacuumSquares (ClassicalLift.source S A) (ClassicalLift.target S A)
    A.space.gradingSignature S.space.gradingSignature)

open Analysis MeasureTheory Analysis.RootDensity Topology

variable {σ : A.G →* (F →L[ℂ] F)} {J : Pairing E F}
  {dg : Measure A.G} [dg.IsHaarMeasure]
  {r : Seminorm ℂ (CompletedTensor E (Analysis.Model P.dim))}
  {s : Seminorm ℂ (CompletedTensor F (Analysis.Model P.dim))} {c : ℝ}
  {T : HC (ClassicalLift.target S A) (Z.Full M)}
  (I : MatrixIntegral dg (coefficients π J) (fun h ↦ P.ω.coeff (1,h)) r s c)
  (hc : Contragredient P.source π σ J)

def IntegralProjection (P : SchrödingerPair S A) (π : A.G →* (E →L[ℂ] E))
    (Z : Model (ClassicalLift.source S A) (ClassicalLift.target S A) α β b)
    (e : Pol ι ≃ₗ[ℂ] vacuumPart P) (M : HC (ClassicalLift.source S A) X)
    (j : X →ₗ[ℂ] E) (T : HC (ClassicalLift.target S A) (Z.Full M))
    {J : Pairing E F} {dg : Measure A.G}
    {r : Seminorm ℂ (CompletedTensor E (Analysis.Model P.dim))}
    {s : Seminorm ℂ (CompletedTensor F (Analysis.Model P.dim))} {c : ℝ}
    (I : MatrixIntegral dg (coefficients π J) (fun h ↦ P.ω.coeff (1,h)) r s c) : Prop :=
  ∃ N : HC (ClassicalLift.target S A) (FinitePart S (full P.ω π)),
  ∃ R : HC (ClassicalLift.target S A) (FinitePart S ((Symplectic.target P.ω).onQuotient I)),
    N.FiniteLength ∧ R.FiniteLength ∧
    RealizesFinite P.target (full P.ω π) N (FinitePart S (full P.ω π)).subtype ∧
    RealizesFinite P.target ((Symplectic.target P.ω).onQuotient I) R
      (FinitePart S ((Symplectic.target P.ω).onQuotient I)).subtype ∧
    ∃ m : Z.Full M →ₗ[ℂ] FinitePart S (full P.ω π),
    ∃ n : FinitePart S (full P.ω π) →ₗ[ℂ] FinitePart S ((Symplectic.target P.ω).onQuotient I),
      T.Respects N m ∧ Function.Surjective m ∧ N.Respects R n ∧ Function.Surjective n ∧
      (∀ p x, (m (Z.q M p x)).val = Analytic.pure P.ω π (e p).val (j x)) ∧
      (∀ p x, (n (m (Z.q M p x))).val = I.form.ker.mkQ (pureTensor (j x) (e p).val)) ∧
      ∃ f : Analytic.Lift P.ω π →L[ℂ] (CompletedTensor E (Analysis.Model P.dim) ⧸ I.form.ker),
        IsQuotientMap f ∧ IsOpenMap f ∧
        (∀ y, f ((differences P.ω π).mkQ y) = I.form.ker.mkQ y) ∧
        (∀ g y, f (full P.ω π g y) = (Symplectic.target P.ω).onQuotient I g (f y)) ∧
        ∀ z, (n z).val = f z.val

include hc

theorem integral_of_smooth (h : SmoothProjection P π Z e M j T) :
    IntegralProjection P π Z e M j T I := by
  have := A.native.inv dg
  have : dg.IsMulRightInvariant := by
    rw [← Measure.inv_eq_self dg]
    infer_instance
  have := hc.left.poly
  have := hc.left.count
  obtain ⟨N,hl,hi,m,⟨hm,ho,hp⟩,_⟩ := h
  obtain ⟨f,hf,hf',hrep,heq⟩ := project_input P.ω I
  obtain ⟨R,hl',hi',n,⟨hn,ho',hp'⟩,_⟩ := finite_projection hi (P.full_smooth π)
    (P.integral_contragredient I hc).left f hf.surjective heq
    (actual_sheets P.dual Z.chart.dual).2 hl
  refine ⟨N,R,hl,hl',hi,hi',m,n,hm,ho,hn,ho',hp,?_,f,hf,hf',hrep,heq,hp'⟩
  intro p x
  rw [hp',Submodule.subtype_apply,hp]
  exact hrep (pureTensor (j x) (e p).val)

include he hx hv in
theorem integral_projection (hr : Z.Realizes M T) (hl : M.FiniteLength) :
    IntegralProjection P π Z e M j T I :=
  integral_of_smooth I hc (smooth_projection he hx hv hr hc.left hl)

end BMSZ.AC.Model
