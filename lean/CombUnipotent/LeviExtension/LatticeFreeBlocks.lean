import CombUnipotent.LeviExtension.ColumnExtraction
import CombUnipotent.LeviExtension.AxisCriterion
import CombUnipotent.LeviExtension.LatticeColumns

/-! # Generation away from zero suffices on each free compact block -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.AC BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open Module

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}

open Columns Analysis.SectionTen.HarishChandra
namespace ParameterLattice

variable {L : ParameterLattice M} [Module Scalars X] [IsScalarTower ℂ Scalars X]

/-- A shifted free block in the family. Its lattice need only generate
on the punctured symbol axis. The evaluation of each lattice vector
on the line through the chosen point lies in the smaller lattice. -/
def HasBlock (L : ParameterLattice M) (x : X) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (r : ι → ℕ) (A : Submodule Plane (ι → Plane))
    (v : ι → X), GradedBlock r A ∧
      Function.Surjective (Punctured.away Columns.s (Punctured.inclusion Columns.t A)) ∧
      (∀ p ∈ A, (∑ i, coeffMap (atFibre (p i)) • v i) ∈ L.A) ∧
      x ∈ Submodule.span Scalars (Set.range v)

omit [IsScalarTower ℂ Scalars X] in
theorem HasBlock.columns {x : X} (h : L.HasBlock x) : L.HasColumns x := by
  obtain ⟨ι,_,r,A,v,ha,hg,hm,hx⟩ := h
  exact ⟨ι,A × ℕ,inferInstance,r,Prod.snd,Columns.columns r A,v,columns_graded,
    span_symbol (Punctured.covers_iff.mpr hg),fun j ↦ hm _ (columns_mem ha j),hx⟩

theorem finite_of_blocks [FiniteDimensional ℂ V]
    (hc : ∀ (r : Scalars) x, x ∈ L.A → r • x ∈ L.A)
    (hz : ∀ x, L.z x = parameter • x)
    (C : L.ConstantSections Scalars) (hs : ClassicalCover s) (hi : FiniteTypes L.fibre.K)
    (ha : (L.localAxis hc hz).Generated) (h : ∀ v, L.HasBlock (C.e v)) :
    L.auxiliary.FiniteLength ∧ (∃ n : ℕ, ∀ x, (L.z ^ n) x ∈ L.A) ∧
      L.fibre.FiniteLength ∧
      ∃ U : Submodule ℂ (X ⧸ L.z.range), L.fibre.Stable U ∧ FiniteDimensional ℂ U ∧
        ∀ x, ∃ n, x ∈ L.fibre.stage U n :=
  finite_of_columns hc hz C hs hi ha fun v ↦ (h v).columns

end ParameterLattice
end BMSZ.Theory.LeviExtension
