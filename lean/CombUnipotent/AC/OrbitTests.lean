import CombUnipotent.AC.DimensionInputs
import CombUnipotent.Analysis.IntegralLeviSplit
import CombUnipotent.Analysis.IntegralMarkTraceAd

/-! # Polynomial tests and the dimension of classical matrix orbits -/

noncomputable section
namespace BMSZ.AC.Boundary
open Module Counting.Continuation Wall AV
open BMSZ.Theory BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open scoped Classical

open Analysis.SectionTen.Moment Orbit Orbit.Levi
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle
open ClassicalSpace.PolarOrbit.Graded ClassicalSpace.PolarOrbit.Infinitesimal
open BMSZ.Moment (Mode)
open DualSpace

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}


/-- A polynomial relation is tested at every point of the specified set. -/
def Dominant {A ι : Type} (S : Set A) (f : A → ι → ℂ) : Prop :=
  ∀ p : MvPolynomial ι ℂ, (∀ x ∈ S, MvPolynomial.eval (f x) p = 0) → p = 0

/-- Bounds for polynomial coordinates include arbitrary products of minors. -/
def TestBound (S : Set (Module.End ℂ V)) (d : ℕ) : Prop :=
  ∀ (n : ℕ) (f : Module.End ℂ V → Fin n → ℂ),
    (∀ i, (fun x ↦ f x i) ∈ Zariski.functions (Module.End ℂ V)) →
    Dominant S f → n ≤ d

def tangent (U : Submodule ℂ (Module.End ℂ V)) (x : Module.End ℂ V) :=
  U.map (ClassicalSpace.PolarOrbit.Infinitesimal.ad x)

def rankAt (U : Submodule ℂ (Module.End ℂ V)) (x : Module.End ℂ V) :=
  finrank ℂ (tangent U x)

def matrices (Q : ClassicalSpace V) : Set (Module.End ℂ V) :=
  Set.range fun g : Q.complexK ↦ g.val.toLinearMap

def coset (g : Q.complexK) (x : Module.End ℂ V) : Set (Module.End ℂ V) :=
  Set.range fun h : isotropy Q x ↦ g.val.toLinearMap * h.val.toLinearMap

/-- Issue 209. The given subset need not be stable. -/
def FinitePieces (Q : ClassicalSpace V) : Prop :=
  ∀ (n : ℕ) (S : Set (Module.End ℂ V)), S ⊆ Q.p → (∀ x ∈ S, x^n = 0) →
    ∃ T : Set (Module.End ℂ V), T.Finite ∧ T ⊆ S ∧
      ∀ x ∈ S, ∃ y ∈ T, x ∈ Mode.graded.orbit Q y

/-- Issue 210. The two off-diagonal blocks at a point of the noncompact summand. -/
def HalfRank (Q : ClassicalSpace V) : Prop :=
  ∀ x ∈ Q.p, tangent Q.k x ≤ Q.p ∧ tangent Q.p x ≤ Q.k ∧
    rankAt Q.p x = rankAt Q.k x ∧ rankAt Q.g x = 2 * rankAt Q.k x

/-- Issue 211. All components of the compact complex group. -/
def GroupBound (Q : ClassicalSpace V) : Prop :=
  TestBound (matrices Q) (finrank ℂ Q.k)

variable [FiniteDimensional ℂ V]

/-- Issue 212. The orbit map and all translates of its stabilizer. -/
def TangentCoordinates (Q : ClassicalSpace V) : Prop :=
  ∀ x ∈ Q.g, rankAt Q.k x ≤ dim (tracePoint Q '' Mode.graded.orbit Q x) ∧
    ∀ (g : Q.complexK) (n : ℕ) (f : Module.End ℂ V →ₗ[ℂ] Fin n → ℂ),
      Function.Surjective (fun y : central Q x ↦ f (g.val.toLinearMap * y.val)) →
        Dominant (coset g x) f

/-- Issue 213. Both orbit models with their actual complex Lie algebras. -/
def OrbitDimension (Q : ClassicalSpace V) : Prop :=
  ∀ x ∈ Q.g, dim (tracePoint Q '' Mode.graded.orbit Q x) = rankAt Q.k x ∧
    TestBound (Mode.graded.orbit Q x) (rankAt Q.k x) ∧
    dim (tracePoint Q '' Mode.full.orbit Q x) = rankAt Q.g x ∧
    TestBound (Mode.full.orbit Q x) (rankAt Q.g x)

/-- Issue 214. No Cartan condition is required for strict drop. -/
def DimensionDrop (Q : ClassicalSpace V) : Prop :=
  ∀ (ys : DualPart), (shape Q ys).Nonempty →
  ∀ T : Set (Module.End ℂ V), T.Nonempty → T ⊆ shapeClosure Q ys →
    Disjoint T (shape Q ys) →
      dim (tracePoint Q '' T) < dim (tracePoint Q '' shape Q ys)

end BMSZ.AC.Boundary
