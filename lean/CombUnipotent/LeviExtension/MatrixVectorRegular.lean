import CombUnipotent.LeviExtension.BaseMatrix
import CombUnipotent.LeviExtension.EffectiveAmbient

/-! # Vector matrix polynomials on the compact cover -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Regular
open Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U] {Q : ClassicalSpace V} {s : Cover G Q}

/-- Polynomial expressions in the matrix entries with arbitrary vector
values belong to the module spanned by the constant functions. -/
theorem matrix_vector_regular {x : G → U} (hx : MatrixMap s x) :
    x ∈ regular (CoverRing.ring s) U := by
  obtain ⟨P, hP, he⟩ := hx
  rw [← funext he]
  clear he
  induction hP with
  | pure p u =>
    exact (regular (CoverRing.ring s) U).smul_mem
      ⟨_, matrix_regular (polynomial_matrix s p)⟩ (Submodule.subset_span ⟨u, rfl⟩)
  | add _ _ hf hg => exact (regular (CoverRing.ring s) U).add_mem hf hg

end BMSZ.Theory.LeviExtension.CompactBase
