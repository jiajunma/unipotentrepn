import CombUnipotent.Theory.GoodIntegralOscillatorCWCompact

/-! # The original topological modules are Fréchet -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms

namespace CW

variable {R : ClassicalGroup} {X Y : Type}
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  {π : R.G →* (X →L[ℂ] X)} {σ : R.G →* (Y →L[ℂ] Y)}

structure Frechet (E : Type) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] : Prop where
  t2 : T2Space E
  first : FirstCountableTopology E
  poly : PolynormableSpace ℂ E
  complete : @CompleteSpace E (IsTopologicalAddGroup.rightUniformSpace _)

theorem Frechet.of_complete (E : Type) [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [T2Space E] [FirstCountableTopology E] [PolynormableSpace ℂ E]
    [CompleteSpace E] : Frechet E :=
  ⟨inferInstance,inferInstance,inferInstance,by
    rw [IsUniformAddGroup.rightUniformSpace_eq]
    infer_instance⟩

theorem Frechet.pair (hx : Frechet X) (hy : Frechet Y) : Frechet (X × Y) := by
  let : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace _
  let : UniformSpace Y := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup Y := isUniformAddGroup_of_addCommGroup
  obtain ⟨_,_,_,_⟩ := hx
  obtain ⟨_,_,_,_⟩ := hy
  exact of_complete _

theorem Frechet.indexed {I : Type} [Fintype I] {E : I → Type} [∀ i, AddCommGroup (E i)]
    [∀ i, Module ℂ (E i)] [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalAddGroup (E i)]
    (h : ∀ i, Frechet (E i)) : Frechet (∀ i, E i) := by
  let : ∀ i, UniformSpace (E i) := fun _ ↦ IsTopologicalAddGroup.rightUniformSpace _
  have : ∀ i, IsUniformAddGroup (E i) := fun _ ↦ isUniformAddGroup_of_addCommGroup
  have : ∀ i, T2Space (E i) := fun i ↦ (h i).t2
  have : ∀ i, FirstCountableTopology (E i) := fun i ↦ (h i).first
  have : ∀ i, PolynormableSpace ℂ (E i) := fun i ↦ (h i).poly
  have : ∀ i, CompleteSpace (E i) := fun i ↦ (h i).complete
  exact of_complete _

theorem Frechet.sub (hx : Frechet X) (N : Submodule ℂ X) (hc : IsClosed (N : Set X)) :
    Frechet N := by
  let : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
  obtain ⟨_,_,_,_⟩ := hx
  have : IsUniformAddGroup N := IsUniformAddGroup.comap N.subtype
  have : FirstCountableTopology N := by
    change FirstCountableTopology ↥(N : Set X)
    infer_instance
  have : CompleteSpace N := IsClosed.completeSpace_coe
  exact of_complete _

theorem ModuleOf.frechet (h : ModuleOf R π) : Frechet X := by
  induction h with
  | lift d p => exact ⟨inferInstance,inferInstance,inferInstance,complete d.ambient⟩
  | scalar => exact .of_complete _
  | twist _ _ ih => exact ih
  | indexed _ ih => exact .indexed ih
  | pair _ _ ih jh => exact .pair ih jh
  | sub _ _ hc _ ih => exact .sub ih _ hc

end CW
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
