import CombUnipotent.Howe.NativeProjections
import CombUnipotent.Howe.PolynomialKernel

/-!
# The first arrow in the comparison of the recursive lifts

Start with the actual source and oscillator. Every preceding algebraic
projection onto those compact-finite vectors induces the indicated
projection onto the next compact-finite space. Keep the factorization
through the polynomial lift of the receiving source.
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
  (Z : Model (ClassicalLift.source S A) (ClassicalLift.target S A) α β b)
  {π : A.G →* (E →L[ℂ] E)}

/-- One arrow for the whole family of previous algebraic quotients.
The factorization and kernel refer to the displayed maps of modules. -/
theorem history_projection (h : CasselmanWallach P.source π) :
    ∃ e : Pol ι ≃ₗ[ℂ] vacuumPart P,
      Z.VacuumMap (Fock.Schrodinger.op P.model.basis) (Analysis.Vacuum.vector P.dim) e ∧
    ∃ N : HC (ClassicalLift.source S A) (FinitePart A π),
      RealizesFinite P.source π N (FinitePart A π).subtype ∧ N.FiniteLength ∧
    ∃ R : HC (ClassicalLift.target S A) (Z.Full N),
      Z.Realizes N R ∧ R.FiniteLength ∧
    ∃ U : HC (ClassicalLift.target S A) (FinitePart S (full P.ω π)),
      RealizesFinite P.target (full P.ω π) U (FinitePart S (full P.ω π)).subtype ∧ U.FiniteLength ∧
    ∃ q : HC.Projection R U,
      (∀ p y, (q.p (Z.q N p y)).val = Analytic.pure P.ω π (e p).val y.val) ∧
      ∀ (X : Type) [AddCommGroup X] [Module ℂ X] (M : HC (ClassicalLift.source S A) X),
        M.FiniteLength → ∀ f : HC.Projection M N,
        ∃ T : HC (ClassicalLift.target S A) (Z.Full M),
          Z.Realizes M T ∧ T.FiniteLength ∧
        ∃ r : HC.Projection T R, ∃ g : HC.Projection T U,
          (∀ p x, r.p (Z.q M p x) = Z.q N p (f.p x)) ∧
          r.p.ker = Submodule.span ℂ {z | ∃ p x, f.p x = 0 ∧ Z.q M p x = z} ∧
          g.p = q.p.comp r.p ∧
          (∀ p x, (g.p (Z.q M p x)).val = Analytic.pure P.ω π (e p).val (f.p x).val) ∧
          (∀ l : Z.Full M →ₗ[ℂ] FinitePart S (full P.ω π),
            (∀ p x, (l (Z.q M p x)).val = Analytic.pure P.ω π (e p).val (f.p x).val) → l = g.p) := by
  obtain ⟨e,he,N,hn,hl,R,hr,hR,U,hU,hu,q,⟨hq,ho,hp⟩,_⟩ := Z.native_smooth h
  refine ⟨e,he,N,hn,hl,R,hr,hR,U,hu,hU,⟨q,hq,ho⟩,hp,?_⟩
  intro X _ _ M hm f
  obtain ⟨hs,ht⟩ := actual_sheets P.dual Z.chart.dual
  obtain ⟨T,ht',_⟩ := Z.realization ht (pair_squares P.dual Z.chart.dual) _ M
  let r := Z.polynomialProjection f ht' hr
  let g : HC.Projection T U := ⟨q.comp r.p,hq.comp r.respects,ho.comp r.onto⟩
  have heq (p x) : (g.p (Z.q M p x)).val =
      Analytic.pure P.ω π (e p).val (f.p x).val := hp p (f.p x)
  refine ⟨T,ht',Z.finite_on_realization hs ht M hm T ht',r,g,Z.polynomialMap_apply f,
    Z.polynomialMap_kernel f,rfl,heq,?_⟩
  intro l hl
  exact Z.on_classes M fun p x ↦ Subtype.ext ((hl p x).trans (heq p x).symm)

end BMSZ.AC.Model
