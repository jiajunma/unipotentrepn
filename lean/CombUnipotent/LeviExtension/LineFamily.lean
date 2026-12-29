import CombUnipotent.LeviExtension.LineBlocks
import CombUnipotent.LeviExtension.LineCoordinates
import CombUnipotent.LeviExtension.LineHull

/-! # One graded enlargement from the local inducing line -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.AC BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open Module

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}
open Columns CompactLift
namespace LocalEvaluation

variable [Module Scalars X] [IsScalarTower ℂ Scalars X]
  {Y : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y] [IsScalarTower ℂ Plane Y]
  (E : LocalEvaluation M Y) {A : Submodule Plane Y}

open Analysis.SectionTen.HarishChandra Punctured
variable {J : Type} {ι : J → Type} [∀ j, Fintype (ι j)]
  {F : ℕ → End ℂ Y} {r : ∀ j, ι j → ℕ}
  {π : ∀ j, Y →ₗ[Plane] (ι j → Plane)} {b : ∀ j, (ι j → Plane) →ₗ[Plane] Y}

/-- The input at $(1,z)$ is evaluation with compatible actions and split
block coordinates. Local generation, the projected columns, all maps
at $(1,0)$ and both punctured identifications follow. -/
theorem finite_family [FiniteDimensional ℂ V]
    (hA : Stable E.ρ A) (hD : Preserves E.D A)
    (C : (E.lattice hA hD).ConstantSections Scalars)
    (hfin : ∀ x, Module.Finite ℂ (translates E.ρ x))
    (hk : ∀ k n x, F n (E.ρ k x) = E.ρ k (F n x))
    (hcov : ∀ k z, ∃ w, ∀ y, E.ρ k (E.D z y) = E.D w (E.ρ k y))
    (hbr : ∀ x y, ∃ z, E.D x * E.D y - E.D y * E.D x = scalar Y t * E.D z)
    (S : Finset Y) (hS : A = enlarge ⊥ E.D S)
    (hs : ClassicalCover s) (hi : FiniteTypes (E.lattice hA hD).fibre.K)
    (ha : CompactLift.Graded F A)
    (hf : ∀ j n y, π j (F n y) = piece (r j) n (π j y))
    (h0 : ∀ j, FullAt ![0,1] (A.map (π j)))
    (hb : ∀ j p, π j (b j p) = p)
    (ho : ∀ j y, b j (π j y) ∈ translates E.ρ y)
    (hx : ∀ x, ∃ j, C.e x ∈ Submodule.span Scalars (Set.range (E.column (b j))))
    (hw : Submodule.span ℂ (homogeneous F) = ⊤)
    (hp : ∀ i : Fin 2, Raises F (fun y ↦ (MvPolynomial.X i : Plane) • y))
    (hd : ∀ a, Raises F (E.D a))
    (d : ∀ j, X →ₗ[Scalars] (ι j → Scalars))
    (hπ : ∀ j y i, d j (E.e y) i = coeffMap (atFibre (π j y i))) :
    (E.lattice hA hD).fibre.FiniteLength ∧ ∃ T : Finset Y, (T : Set Y) ⊆ homogeneous F ∧
      CompactLift.Graded F (enlarge A E.D T) ∧
      ((enlarge A E.D T).restrictScalars ℂ).map (E.atZero hA hD) = ⊤ ∧
      Stable E.ρ (enlarge A E.D T) ∧
      (∀ P : Y → Y, (∀ y, P y ∈ translates E.ρ y) →
        ∀ y ∈ enlarge A E.D T, P y ∈ enlarge A E.D T) ∧
      Module.Finite (part E.D) (overPart E.D (enlarged_stable (A := A) (D := E.D) (T := T))) ∧
      IsNoetherian (part E.D) (overPart E.D (enlarged_stable (A := A) (D := E.D) (T := T))) ∧
      ∀ j, Both (π j) (enlarge A E.D T) :=
  ParameterLattice.finite_family_of_lifts C E.ρ hfin hk hcov hbr S hS hA hs hi
    (E.closed hA hD) (E.parameter_action hA hD) (E.generated hA hD S hS) ha hf h0
    (fun j ↦ E.projected hA hD (π j) (b j) (ho j)) hx
    (E.atZero hA hD) (E.onto_of_blocks hA hD C hx) hw hp hd (E.atZero_lie hA hD)
    (fun j ↦ E.coordinates hA hD (d j))
    (fun j ↦ E.coordinates_onto hA hD (d j) (π j) (b j) (hb j) (hπ j))
    (fun j ↦ E.coordinates_atZero hA hD (d j) (π j) (hπ j))

end LocalEvaluation
end BMSZ.Theory.LeviExtension
