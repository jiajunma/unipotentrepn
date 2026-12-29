import CombUnipotent.Howe.TensorKernels
import CombUnipotent.Howe.AlgebraicTraceCompact
import CombUnipotent.Howe.SheetTests
import CombUnipotent.Howe.GoodAscending

/-!
# The global polynomial relation on the algebraic tensor

A finite-dimensional compact test on each orbit gives a polynomial
on its Hom space. The ascending chain condition on the original
module suffices to choose a single polynomial for the entire Hom.
-/

noncomputable section
namespace BMSZ.AC

open Module LinearMap Analysis.Polar.Lie Analysis.RootDensity
open ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.HarishChandra
open scoped ComplexConjugate

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X]
  {Q : ClassicalSpace V} {s : Cover G Q} {R : Signature}

open Polynomial
variable [FiniteDimensional ℂ V] (M : HC s X) (A : CartanAxes Q R)

omit [FiniteDimensional ℂ V] in
theorem HC.finite_orbits (x : X) :
    FiniteDimensional ℂ (Analysis.SectionTen.HarishChandra.orbit M.onCompact x) := by
  obtain ⟨U,hu,hf,hx⟩ := M.orbit x
  apply Submodule.finiteDimensional_of_le (S₂ := U)
  exact Submodule.span_le.mpr (by rintro _ ⟨k,rfl⟩; exact hu k.val x hx)

theorem HC.tensor_local (h : FiniteTypes M.onCompact) (x : X) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ x ∈ rankKernel (aeval (A.tensor M.realD) p) := by
  obtain ⟨U,hu,hf,hx⟩ := M.orbit x
  obtain ⟨B,hb,hle,hB⟩ := h.saturate_hom (definingCompact s) U (fun k ↦ hu k.val)
  obtain ⟨p,hp,he⟩ := Analysis.SectionTen.HarishChandra.annihilator _ B
    (hB (A.tensor M.realD) (M.tensor_onCompact A))
  exact ⟨p,hp,rank_kernel_iff.mpr (fun f hf ↦ he f (hle hf)) hx⟩

theorem HC.tensor_relation (hs : Sheet s) (hf : FiniteTypes M.K)
    (h : WellFounded ((· > ·) : M.Parts → _ → Prop)) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ aeval (A.tensor M.realD) p = 0 :=
  M.uniform_relation h
    (M.invariant_kernel hs (M.tensor_onCompact A) (M.tensor_commutator A))
    (M.tensor_local A (M.reg.real_finiteTypes hs hf))

end BMSZ.AC
