import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Analysis.Complex.Basic

/-! # The effective ring acting on the source symbol -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct


variable (P N : Type) [CommRing P] [Algebra ℂ P] [AddCommGroup N] [Module P N]

abbrev coeff := P ⧸ Module.annihilator P N

def projection : P →ₐ[ℂ] coeff P N := Ideal.Quotient.mkₐ ℂ _

theorem projection_onto : Function.Surjective (projection P N) :=
  Ideal.Quotient.mkₐ_surjective _ _

theorem projection_zero (p : P) (h : p ∈ Module.annihilator P N) :
    projection P N p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h

theorem unit_generated : Algebra.adjoin ℂ (Set.range (projection P N) ∪ {1,1}) = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨p,rfl⟩ := projection_onto P N z
  exact Algebra.subset_adjoin (Or.inl (Set.mem_range_self p))

/-- Use locally, to avoid overlap with quotient module structures. -/
abbrev coeffModule := (Module.isTorsionBySet_annihilator P N).module

theorem projection_smul (p : P) (x : N) :
    letI := coeffModule P N
    projection P N p • x = p • x := rfl

omit [Algebra ℂ P] in
theorem coeff_finite [Module.Finite P N] :
    letI := coeffModule P N
    Module.Finite (coeff P N) N := by
  let := coeffModule P N
  exact Module.Finite.of_restrictScalars_finite P _ _

end BMSZ.Theory.LeviExtension.Effective
