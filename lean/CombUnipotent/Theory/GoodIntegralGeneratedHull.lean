import CombUnipotent.Theory.GoodIntegralGeneratedExtension

/-! # Finite dimensional compact spans of generators -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Generation
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Module MeasureTheory QuotientDual
open scoped Classical

variable {V X : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  {K D I : Type*} [Group K] [Group D] [Fintype I]
  [TopologicalSpace X] {i : K →* D} {t : D →* (X →L[ℂ] X)}
  {P : Paths V D I} {A : Coordinate V → Module.End ℂ X}

def Preserves (i : K →* D) (t : D →* (X →L[ℂ] X)) (S : Submodule ℂ X) : Prop :=
  ∀ k x, x ∈ S → t (i k) x ∈ S

theorem in_finite {S : Submodule ℂ X} (h : Preserves i t S)
    (f : FiniteDimensional ℂ S) {x} (hx : x ∈ S) : FiniteOrbit i t x := by
  apply Submodule.finiteDimensional_of_le (S₂ := S)
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  exact h k x hx

theorem compact_span {s : Set X} (hf : s.Finite) (hv : ∀ x ∈ s, FiniteOrbit i t x) :
    ∃ S : Submodule ℂ X, s ⊆ S ∧ Preserves i t S ∧ FiniteDimensional ℂ S := by
  induction s, hf using Set.Finite.induction_on with
  | empty => exact ⟨⊥,Set.empty_subset _,fun k x h ↦ by
      rw [Submodule.mem_bot] at *
      rw [h,map_zero],inferInstance⟩
  | @insert x s _ _ ih =>
    obtain ⟨S,hs,hS,f⟩ := ih (fun y hy ↦ hv y (Set.mem_insert_of_mem _ hy))
    let R := Submodule.span ℂ (Set.range fun k ↦ t (i k) x)
    have : FiniteDimensional ℂ R := hv x (Set.mem_insert _ _)
    refine ⟨R ⊔ S,?_,?_,inferInstance⟩
    · rintro y (he|hy)
      · subst y
        apply Submodule.mem_sup_left
        have hx : t (i 1) x ∈ R := Submodule.subset_span (Set.mem_range_self 1)
        rw [map_one,map_one] at hx
        exact hx
      exact Submodule.mem_sup_right (hs hy)
    intro k y hy
    obtain ⟨u,hu,v,hv',rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add]
    apply Submodule.add_mem_sup _ (hS k v hv')
    have hr : R ≤ R.comap (t (i k)).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨l,rfl⟩
      change t (i k) (t (i l) x) ∈ R
      have hu' : t (i (k*l)) x ∈ R := Submodule.subset_span (Set.mem_range_self _)
      rw [map_mul,map_mul] at hu'
      exact hu'
    exact hr hu

end BMSZ.Theory.GoodIntegral.Generation
