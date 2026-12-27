import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import CombUnipotent.Analysis.IntegralTenMetricFinite

/-! # A common eigenvector for two positive invariant forms -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

variable {G : Type*} [Group G] {X : Type u} [AddCommGroup X] [Module ℂ X]
  [TopologicalSpace X] {t : G →* (X →L[ℂ] X)} {B : Form X}

variable {C : Form X}
namespace Metric

variable (b : UnitaryForm (fun g ↦ t g) B) (c : UnitaryForm (fun g ↦ t g) C)

include b c in
theorem eigenvector (S : Submodule ℂ X) [FiniteDimensional ℂ S] [Nontrivial S]
    (h : ∀ x ∈ S, ∃ y ∈ S, B y = C x) :
    ∃ (r : ℂ) (x : X), r ≠ 0 ∧ x ≠ 0 ∧ C x = r • B x := by
  have hr (x : S) : ∃ y : S, B y = C x := by
    obtain ⟨y,hy,he⟩ := h x x.prop
    exact ⟨⟨y,hy⟩,he⟩
  choose f hf using hr
  let T : Module.End ℂ S :=
    { toFun := f
      map_add' := by
        intro x y
        apply Subtype.ext
        apply injective b
        simp [hf]
      map_smul' := by
        intro a x
        apply Subtype.ext
        apply injective b
        simp [hf] }
  obtain ⟨z,hz⟩ := Module.End.exists_eigenvalue T
  obtain ⟨x,hx,hn⟩ := hz.exists_hasEigenvector
  have nx : (x:X) ≠ 0 := fun h ↦ hn (Subtype.ext h)
  have e : C x = conj z • B x := by
    rw [← hf]
    change B (T x) = _
    rw [Module.End.mem_eigenspace_iff.mp hx]
    simp
  refine ⟨conj z,x,?_,nx,e⟩
  intro hz
  apply nx
  apply injective c
  rw [e,hz,zero_smul,map_zero]

def proportionalSpace (B C : Form X) (z : ℂ) : Submodule ℂ X where
  carrier := {x | C x = z • B x}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change C x = _ at hx
    change C y = _ at hy
    change C _ = _
    rw [map_add,map_add,hx,hy,smul_add]
  smul_mem' := by
    intro a x hx
    change C x = _ at hx
    change C _ = _
    rw [map_smulₛₗ,map_smulₛₗ,hx,smul_comm]

end Metric

end InductionStep

end BMSZ.Analysis.SectionTen
