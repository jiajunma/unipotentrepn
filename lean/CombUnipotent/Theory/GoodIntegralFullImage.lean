import CombUnipotent.Theory.GoodIntegralFullTwists
import CombUnipotent.Analysis.StarCompactInvariant
import CombUnipotent.Analysis.OpenCellCompactTenInduction

/-! # The equivariant tensor map inferred from the integral rule -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.FullBound
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

open ClassicalGroup StarExact StarExact.IntegralTests CompletedTensor Symplectic.Two
open Heisenberg.TensorIdentification
attribute [local instance] StarExact.full_smul
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  (F : ClassicalGroup.Family A U R s xs q)
  {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] [FirstCountableTopology X]
  {π : A.G →* (X →L[ℂ] X)} {L : Sections R} {Y : Sections U}

/-- The map alone, before applying any formula for the target cycle. -/
def Image (π : A.G →* (X →L[ℂ] X)) (L : Sections R) (Y : Sections U) : Prop :=
  ∃ p : CompletedTensor X L.X →L[ℂ] Y.X, Function.Surjective p ∧
    (∀ g x z, p (pureTensor (π g x) (L.τ (F.j g) z)) = p (pureTensor x z)) ∧
    ∀ k x z, p (pureTensor x (L.τ (F.ι k) z)) = Y.τ k (p (pureTensor x z))

variable {V B : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup B] [Module ℂ B] [TopologicalSpace B]
  {J : Pairing X V} {b : Pairing L.X B}

omit [PolynormableSpace ℂ X] [FirstCountableTopology X] in
theorem image_of_tests
    (h : Presents A.dg (coefficients π J) b (L.τ ∘ F.j) (L.τ ∘ F.ι) Y.τ) :
    Image F π L Y := by
  have := A.right
  obtain ⟨p,⟨I⟩,hp⟩ := h
  have hπ (g u x y) : coefficients π J g (π u x) y = coefficients π J (g*u) x y := by
    simp only [Symplectic.coefficients,map_mul]
    rfl
  have ha (g h z) : L.τ (F.j g) (L.τ (F.j h) z) = L.τ (F.j (g*h)) z := by
    rw [map_mul,map_mul]
    rfl
  refine ⟨p,I.onto,fun g x z ↦ ?_,fun k x z ↦ ?_⟩
  · have eq := I.invariant π hπ ha g (pureTensor x z)
    rwa [StarExact.diagonal,CompletedTensor.map_pure] at eq
  have eq := hp k (pureTensor x z)
  rwa [CompletedTensor.map_pure] at eq

end BMSZ.Theory.GoodIntegral.FullBound
