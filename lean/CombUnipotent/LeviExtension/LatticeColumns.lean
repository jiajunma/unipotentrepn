import CombUnipotent.LeviExtension.LatticeAxis
import CombUnipotent.LeviExtension.ColumnChoice
import CombUnipotent.LeviExtension.LatticeSpecialization

/-! # Specialization from homogeneous columns and finite compact generation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.AC BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open Module

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}

open Columns Analysis.SectionTen.HarishChandra
namespace ParameterLattice

variable {L : ParameterLattice M} [Module Scalars X] [IsScalarTower ℂ Scalars X]

/-- A finite block containing a given section. The lifts may form an
arbitrary family. The only spanning test is at the symbol (0,1). -/
def HasColumns (L : ParameterLattice M) (x : X) : Prop :=
  ∃ (ι κ : Type) (_ : Fintype ι) (r : ι → ℕ) (d : κ → ℕ) (F : Matrix ι κ Plane)
    (v : ι → X), Graded r d F ∧
    Submodule.span ℂ (Set.range (F.map (MvPolynomial.eval ![0,1])).col) = ⊤ ∧
    (∀ j, (∑ i, coeffMap (atFibre (F i j)) • v i) ∈ L.A) ∧
    x ∈ Submodule.span Scalars (Set.range v)

variable (hc : ∀ (r : Scalars) x, x ∈ L.A → r • x ∈ L.A)
  (hz : ∀ x, L.z x = parameter • x)

include hc hz in
theorem clear_of_columns {x : X} (h : L.HasColumns x) :
    ∃ n : ℕ, (L.z ^ n) x ∈ L.A := by
  classical
  obtain ⟨ι,κ,_,r,d,F,v,hF,h0,hc',hx⟩ := h
  obtain ⟨n,hn⟩ := clear_graded hF h0 (L.localAxis hc hz).lattice v hc'
  exact ⟨n,L.clear_span hc hz hx hn⟩

/-- Specialization at the actual point of the line, allowing reducibility.
The conclusion includes a generating compact space for the second axis. -/
theorem finite_of_columns [FiniteDimensional ℂ V]
    (C : L.ConstantSections Scalars) (hs : ClassicalCover s) (hi : FiniteTypes L.fibre.K)
    (ha : (L.localAxis hc hz).Generated) (h : ∀ v, L.HasColumns (C.e v)) :
    L.auxiliary.FiniteLength ∧ (∃ n : ℕ, ∀ x, (L.z ^ n) x ∈ L.A) ∧
      L.fibre.FiniteLength ∧
      ∃ U : Submodule ℂ (X ⧸ L.z.range), L.fibre.Stable U ∧ FiniteDimensional ℂ U ∧
        ∀ x, ∃ n, x ∈ L.fibre.stage U n := by
  exact constant_sections_finite C (L.localAxis hc hz)
    (fun v ↦ clear_of_columns hc hz (h v)) hs hi ((L.localAxis hc hz).auxiliary_ascending ha)

end ParameterLattice
end BMSZ.Theory.LeviExtension
