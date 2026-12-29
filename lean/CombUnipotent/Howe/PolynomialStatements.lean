import CombUnipotent.AC.Length

/-!
# The algebraic action assertions in JAMS §8.2

These predicates refer to the given action formulas and full
quotient. The compact derivative uses one curve for every polynomial
and every test functional. No length assertion is made here.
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

/-- The normalization specifies the vacuum derivative without any choice
of oscillator or realization of the source. -/
def VacuumDirections (s : Cover G Q) (t : Cover H P) : Prop :=
  ClassicalCover t → Cycle.Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature →
  ∀ A : P.k, ∃ c : ℂ → H, c 0 = 1 ∧ ContinuousAt (fun z ↦ t.vacuum (c z)) 0 ∧
    (∀ u : Coordinate W, HasDerivAt (fun z ↦ u (t.rep (c z)).toLinearMap) (u A.val) 0) ∧
    HasDerivAt (fun z ↦ t.vacuum (c z)) ((((Q.gradingSignature.2 : ℂ) -
      Q.gradingSignature.1) * LinearMap.trace ℂ _ (P.positiveAction A)) / 2) 0

namespace Model

variable (Z : Model s t α β b)

def PolynomialLie : Prop :=
  ∃ D : P.g →ₗ[ℂ] Module.End ℂ (Pol ι), (∀ A, D A = Z.omegaLeft A) ∧
    ∀ A B, D (bracket A B) = D A * D B - D B * D A

def PolynomialCompact : Prop :=
  ClassicalCover t → ∃ K : H →* Module.End ℂ (Pol ι),
    (∀ k p, K k p = b.move k p) ∧ Rational t K ∧
    ∀ k (A : P.g) p, K k (Z.omegaLeft A p) =
      Z.omegaLeft ⟨(t.rep k).conj A.val,P.conj_mem_g (t.compact k).1 A.prop⟩ (K k p)

def PolynomialDifferential : Prop :=
  ClassicalCover t → Cycle.Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature →
  ∀ A : P.k, ∃ c : ℂ → H, c 0 = 1 ∧ ContinuousAt (fun z ↦ t.vacuum (c z)) 0 ∧
    (∀ u : Coordinate W, HasDerivAt (fun z ↦ u (t.rep (c z)).toLinearMap) (u A.val) 0) ∧
    ∀ (p : Pol ι) (f : Dual ℂ (Pol ι)),
      HasDerivAt (fun z ↦ f (b.move (c z) p)) (f (Z.omegaLeft ⟨A.val,(P.mem_k.mp A.prop).1⟩ p)) 0

def Realization : Prop :=
  ClassicalCover t → Cycle.Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature →
  ∀ (X : Type) [AddCommGroup X] [Module ℂ X] (M : HC s X), ∃! T : HC t (Z.Full M), Z.Realizes M T

end Model
end BMSZ.AC
