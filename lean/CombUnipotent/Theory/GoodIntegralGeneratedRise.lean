import CombUnipotent.Theory.GoodIntegralGeneratedHull

/-! # One stage of a filtration by derivatives -/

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

def rise (A : Coordinate V → Module.End ℂ X) (S : Submodule ℂ X) :=
  S ⊔ Submodule.span ℂ {y | ∃ a x, x ∈ S ∧ A a x = y}

omit [TopologicalSpace X] in
theorem mem_rise {S : Submodule ℂ X} (a : Coordinate V) {x : X} (hx : x ∈ S) :
    A a x ∈ rise A S :=
  Submodule.mem_sup_right (Submodule.subset_span ⟨a,x,hx,rfl⟩)

omit [TopologicalSpace X] in
theorem rise_le {S T : Submodule ℂ X}
    (h : S ≤ T) (ha : ∀ a x, x ∈ S → A a x ∈ T) : rise A S ≤ T := by
  refine sup_le h (Submodule.span_le.mpr ?_)
  rintro _ ⟨a,x,hx,rfl⟩
  exact ha a x hx

theorem finite_rise (B : Moment.Differential P t) {S : Submodule ℂ X}
    (h : FiniteDimensional ℂ S) : FiniteDimensional ℂ (rise B.act S) := by
  let R := fun j ↦ S.map (B.atLine j)
  let : ∀ j : I, FiniteDimensional ℂ (R j) := fun j ↦ by unfold R; infer_instance
  have : FiniteDimensional ℂ ↥(⨆ j, R j) := by infer_instance
  apply Submodule.finiteDimensional_of_le (S₂ := S ⊔ ⨆ j, R j)
  apply rise_le le_sup_left
  intro a x hx
  rw [Moment.Differential.act_apply]
  refine Submodule.mem_sup_right (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_)
  exact (le_iSup R j : R j ≤ _) ⟨x,hx,rfl⟩

end BMSZ.Theory.GoodIntegral.Generation
