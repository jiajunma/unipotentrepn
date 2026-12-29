import CombUnipotent.LeviExtension.FiniteBlock
import CombUnipotent.Analysis.ThetaLength
import CombUnipotent.Analysis.NativeFullAdmissible

/-! # A compact generating block and all its derivative spaces -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.SectionTen.HarishChandra Analysis.StarExact.Decay
open GoodIntegral.Generation GoodOscillator
open scoped Classical

variable {E V : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  (A : Coordinate V → Module.End ℂ E) (T : Module.End ℂ E)
  {U : Submodule ℂ E} (ht : ∀ a x, T (A a x) = A a (T x))

include ht

theorem stable_rise (h : ∀ x ∈ U, T x ∈ U) :
    ∀ x ∈ rise A U, T x ∈ rise A U := by
  suffices rise A U ≤ (rise A U).comap T from fun _ hx ↦ this hx
  refine rise_le (fun x hx ↦ Submodule.mem_sup_left (h x hx)) ?_
  intro a x hx
  rw [Submodule.mem_comap,ht]
  exact mem_rise a (h _ hx)

theorem stable_spaces (h : ∀ x ∈ U, T x ∈ U) (n : ℕ) :
    ∀ x ∈ spaces A U n, T x ∈ spaces A U n := by
  induction n with
  | zero =>
    intro x hx
    rw [spaces,Submodule.mem_bot] at hx
    rw [hx,map_zero]
    exact Submodule.zero_mem _
  | succ n ih =>
    cases n with
    | zero => exact h
    | succ n => exact stable_rise A T ht ih

end BMSZ.Theory.LeviExtension
