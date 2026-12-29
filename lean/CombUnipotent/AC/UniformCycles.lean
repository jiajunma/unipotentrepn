import CombUnipotent.AC.QuotientBound
import CombUnipotent.AC.HCAnnihilator
import CombUnipotent.Howe.ConvergentProjection

/-! # A common transfer before choosing the representation or either projection -/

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
  {T : HC (ClassicalLift.target S A) (Z.Full M)}
  {xs ys : DualPart}

open Orbit Orbit.Levi OrbitFibre Bundles Cycle Cayley.KS
open Homogeneous hiding Poly
open scoped Fibres
open Analysis MeasureTheory Analysis.RootDensity Topology

set_option maxHeartbeats 1200000

variable [SMulCommClass (Poly A.V) (Poly S.V) (Pol ι)]
  [IsScalarTower ℂ (Poly A.V) (Pol ι)] [IsScalarTower ℂ (Poly S.V) (Pol ι)]
  [SMulCommClass (Poly A.V) ℂ (Pol ι)]

variable (hs : ClassicalCover (ClassicalLift.source S A))
  (ht : ClassicalCover (ClassicalLift.target S A))

variable (Z)

/-- The two maps and their kernels are fixed before the six filtrations. -/
def OnPair (M : HC (ClassicalLift.source S A) X)
    (T : HC (ClassicalLift.target S A) (Z.Full M))
    {D : Type} [AddCommGroup D] [Module ℂ D]
    {N : HC (ClassicalLift.target S A) Y} {R : HC (ClassicalLift.target S A) D}
    (p : HC.Projection T N) (q : HC.Projection N R) (xs : DualPart)
    (u : GroupOf (ClassicalLift.source S A) (DualPart.momentDescent xs (finrank ℂ A.V)) →ₗ[ℂ]
      GroupOf (dualCover (ClassicalLift.target S A)) xs) : Prop :=
  N.FiniteLength ∧ R.FiniteLength ∧ (HC.sub p.respects.ker).FiniteLength ∧
  (HC.sub q.respects.ker).FiniteLength ∧
  ∀ (F : HC.Filtration M) (U : HC.Filtration T) (A : HC.Filtration N)
    (B : HC.Filtration R) (K : HC.Filtration (HC.sub p.respects.ker))
    (D : HC.Filtration (HC.sub q.respects.ker)),
    Measurements Z hs ht M T p q F U A B K D xs u

/-- Fix the orbit transfer once, allowing every realization of the full action. -/
def UniformCycles (xs : DualPart)
    (u : GroupOf (ClassicalLift.source S A) (DualPart.momentDescent xs (finrank ℂ A.V)) →ₗ[ℂ]
      GroupOf (dualCover (ClassicalLift.target S A)) xs) : Prop :=
  Geometric (ClassicalLift.source S A) (ClassicalLift.target S A)
    (DualPart.momentDescent xs (finrank ℂ A.V)) xs u hs ht ∧
  ∀ (X : Type) [AddCommGroup X] [Module ℂ X] (M : HC (ClassicalLift.source S A) X),
    M.FiniteLength → M.bounded (DualPart.momentDescent xs (finrank ℂ A.V)) →
    ∀ T, Z.Realizes M T → T.FiniteLength ∧ (∀ U : HC.Filtration T, U.Supported xs) ∧
    ∀ (Y D : Type) [AddCommGroup Y] [Module ℂ Y] [AddCommGroup D] [Module ℂ D]
      (N : HC (ClassicalLift.target S A) Y) (R : HC (ClassicalLift.target S A) D)
      (p : HC.Projection T N) (q : HC.Projection N R), OnPair (Z := Z) hs ht M T p q xs u

theorem uniform_cycles
    (hv : Cycle.Stabilizer.VacuumSquares (ClassicalLift.source S A) (ClassicalLift.target S A)
      A.space.gradingSignature S.space.gradingSignature)
    (h : DualPart.RegularDescent xs (finrank ℂ A.V)) (ho : (shape S.space xs).Nonempty) :
    ∃ u, UniformCycles (Z := Z) hs ht xs u := by
  obtain ⟨u,hu,H⟩ := quotient_comparison Z hs ht hv h ho
  refine ⟨u,hu,?_⟩
  intro X _ _ M hm hb T hr
  obtain ⟨T',hr',hl,hs',h'⟩ := H X M hm hb
  have eq := (Z.realization ht hv X M).unique hr' hr
  subst T'
  exact ⟨hl,hs',h'⟩

end BMSZ.AC.Model
