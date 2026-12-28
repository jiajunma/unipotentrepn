import CombUnipotent.Theory.GoodIntegralGeneratedStart
import CombUnipotent.Analysis.QuotientDualDescent

/-! # Finite sets of generators and compact finite remainders -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Generation
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Module MeasureTheory QuotientDual
open scoped Classical

variable {V X : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  {K D I : Type*} [Group K] [Group D] [Fintype I]
  [TopologicalSpace X] {i : K →* D} {t : D → X →L[ℂ] X}
  {P : Paths V D I} {F : Layers V X}

def FiniteGeneration (i : K →* D) (t : D → X →L[ℂ] X) (A : Coordinate V → Module.End ℂ X) : Prop :=
  ∃ s : Set X, s.Finite ∧ (∀ x ∈ s, FiniteOrbit i t x) ∧
    ∀ S : Submodule ℂ X, Stable A S → s ⊆ S → (∀ x ∈ S, FiniteOrbit i t x) →
      ∀ x, FiniteOrbit i t x → x ∈ S

theorem from_good (h : Layers.Good P i t F) :
    ∃ s : Set X, s.Finite ∧ (∀ x ∈ s, FiniteOrbit i t x) ∧
      ∀ S : Submodule ℂ X, Stable F.act S → s ⊆ S →
        ∀ x, FiniteOrbit i t x → x ∈ S := by
  obtain ⟨N,hN⟩ := start h
  have := h.finite N
  have fg := Submodule.fg_range (F.space N).subtype
  rw [Submodule.range_subtype] at fg
  obtain ⟨s,hf,hs⟩ := Submodule.fg_def.mp fg
  refine ⟨s,hf,fun x hx ↦ (h.exhausts x).mpr ⟨N,?_⟩,fun S hu hv ↦ hN S hu ?_⟩
  · exact (congrArg (fun U : Submodule ℂ X ↦ x ∈ U) hs).mp (Submodule.subset_span hx)
  rw [← hs]
  exact Submodule.span_le.mpr hv

theorem sub {x y : X} (hx : FiniteOrbit i t x) (hy : FiniteOrbit i t y) :
    FiniteOrbit i t (x-y) := by
  let R := fun z ↦ Submodule.span ℂ (Set.range fun k ↦ t (i k) z)
  have : FiniteDimensional ℂ (R x) := hx
  have : FiniteDimensional ℂ (R y) := hy
  apply Submodule.finiteDimensional_of_le (S₂ := R x ⊔ R y)
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  change t (i k) (x-y) ∈ R x ⊔ R y
  rw [map_sub]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.subset_span
    (Set.mem_range_self k))) (Submodule.mem_sup_right (Submodule.subset_span
    (Set.mem_range_self k)))

end BMSZ.Theory.GoodIntegral.Generation
