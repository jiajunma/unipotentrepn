import CombUnipotent.LeviExtension.SymbolCompact
import CombUnipotent.LeviExtension.LineFamily

/-! # From finite generation of the symbol at one point to both punctured axes -/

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

/-- The full local family with the zero sublattice. Its ambient
quotient depends only on the action of the local parameter. -/
def ambient : ParameterLattice M :=
  E.lattice (stable_bot E.ρ) (by
    intro a y hy
    simp only [Submodule.mem_bot] at hy ⊢
    rw [hy,map_zero])

def constants (hk : Stable E.ρ A) (hd : Preserves E.D A)
    (C : E.ambient.ConstantSections Scalars) : (E.lattice hk hd).ConstantSections Scalars where
  e := C.e
  action := C.action
  generates := C.generates
  scalar := C.scalar

variable {J : Type} {ι : J → Type} [∀ j, Fintype (ι j)]
  {F : ℕ → End ℂ Y} {r : ∀ j, ι j → ℕ}
  {π : ∀ j, Y →ₗ[Plane] (ι j → Plane)} {b : ∀ j, (ι j → Plane) →ₗ[Plane] Y}

/-- Only the symbol at $(0,1)$ has to be finite over the coordinate
operators. All blocks use a single finite family. -/
theorem family_of_symbol [FiniteDimensional ℂ V]
    (C : E.ambient.ConstantSections Scalars)
    (hfin : ∀ x, Module.Finite ℂ (translates E.ρ x))
    (hk : ∀ k n x, F n (E.ρ k x) = E.ρ k (F n x))
    (hcov : ∀ k z, ∃ w, ∀ y, E.ρ k (E.D z y) = E.D w (E.ρ k y))
    (hbr : ∀ x y, ∃ z, E.D x * E.D y - E.D y * E.D x = scalar Y t * E.D z)
    (hs : ClassicalCover s) (hi : FiniteTypes E.ambient.fibre.K)
    (hf : ∀ j n y, π j (F n y) = piece (r j) n (π j y))
    (hb : ∀ j p, π j (b j p) = p)
    (ho : ∀ j y, b j (π j y) ∈ translates E.ρ y)
    (hx : ∀ x, ∃ j, C.e x ∈ Submodule.span Scalars (Set.range (E.column (b j))))
    (hw : Submodule.span ℂ (homogeneous F) = ⊤)
    (hp : ∀ i : Fin 2, Raises F (fun y ↦ (MvPolynomial.X i : Plane) • y))
    (hd : ∀ a, Raises F (E.D a))
    (d : ∀ j, X →ₗ[Scalars] (ι j → Scalars))
    (hπ : ∀ j y i, d j (E.e y) i = coeffMap (atFibre (π j y i)))
    (h : Module.Finite (part E.D) (symbolPoint E.D)) :
    E.ambient.fibre.FiniteLength ∧ ∃ P : Submodule Plane Y, ∃ hP : Preserves E.D P,
      (∃ S : Finset Y, (S : Set Y) ⊆ homogeneous F ∧ P = enlarge ⊥ E.D S) ∧
      CompactLift.Graded F P ∧ Stable E.ρ P ∧
      (∀ f : Y → Y, (∀ y, f y ∈ translates E.ρ y) → ∀ y ∈ P, f y ∈ P) ∧
      Module.Finite (part E.D) (overPart E.D hP) ∧
      IsNoetherian (part E.D) (overPart E.D hP) ∧ ∀ j, Both (π j) P := by
  classical
  obtain ⟨S,hS,hA,ha,he⟩ := compact_point_lifts E.D hw hfin hk hcov hp hd h
  have h0 := fun j ↦ point_blocks E.D he (π j) (fun p ↦ ⟨b j p,hb j p⟩)
  obtain ⟨hl,T,ht,hg,_,hu,hf',hm,hn,hb'⟩ :=
    E.finite_family hA enlarged_stable (E.constants hA enlarged_stable C) hfin hk hcov hbr
      S rfl hs hi ha hf h0 hb ho hx hw hp hd d hπ
  refine ⟨hl,_,enlarged_stable,⟨S ∪ T,?_,enlarge_twice E.D ⊥ S T⟩,hg,hu,hf',hm,hn,hb'⟩
  rw [Finset.coe_union]
  exact Set.union_subset hS ht

end LocalEvaluation
end BMSZ.Theory.LeviExtension
