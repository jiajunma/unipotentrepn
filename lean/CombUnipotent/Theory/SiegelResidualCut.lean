import CombUnipotent.Theory.SiegelResidualLength

/-! # Coordinate projections and their invariant support -/

noncomputable section

namespace BMSZ.Theory.SiegelResidual
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open SiegelFrobenius MeasureTheory

open StarExact.IntegralTests
variable {G X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {π : G → X →L[ℂ] X}
variable {I : Type} {V : I → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, TopologicalSpace (V i)]
  {σ : ∀ i, G → V i →L[ℂ] V i}

def cut (V : I → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, TopologicalSpace (V i)] (J : Finset I) : (∀ i, V i) →L[ℂ] (∀ i, V i) :=
  ContinuousLinearMap.pi fun i ↦ if i ∈ J then ContinuousLinearMap.proj i else 0

theorem cut_apply (J : Finset I) (v : ∀ i, V i) (i : I) :
    cut V J v i = if i ∈ J then v i else 0 := by
  unfold cut
  rw [ContinuousLinearMap.pi_apply]
  split <;> rfl

def HasSupport (J : Finset I) (v : ∀ i, V i) := ∀ i ∉ J, v i = 0

theorem fixed {J : Finset I} {v : ∀ i, V i} (h : HasSupport J v) : cut V J v = v := by
  funext i
  rw [cut_apply]
  split
  · rfl
  · exact (h i ‹_›).symm

theorem support (J : Finset I) (v : ∀ i, V i) : HasSupport J (cut V J v) := by
  intro i hi
  rw [cut_apply,ite_eq_right hi]

theorem commute (σ : ∀ i, G → V i →L[ℂ] V i) (J : Finset I) (g) (v) :
    cut V J (piAct σ g v) = piAct σ g (cut V J v) := by
  funext i
  change cut V J (piAct σ g v) i = σ i g (cut V J v i)
  rw [cut_apply,cut_apply]
  split
  · rfl
  · rw [map_zero]

theorem cut_compl [Fintype I] (J : Finset I) (v : ∀ i, V i) :
    cut V Jᶜ v = 0 ↔ HasSupport J v := by
  constructor
  · intro h i hi
    have := congrFun h i
    rwa [cut_apply,ite_eq_left (Finset.mem_compl.mpr hi),Pi.zero_apply] at this
  intro h
  funext i
  rw [cut_apply,Pi.zero_apply]
  split
  · exact h i (Finset.mem_compl.mp ‹_›)
  rfl

omit [∀ i, Module ℂ (V i)] [∀ i, TopologicalSpace (V i)] in
theorem separating (hv : ∀ i, ∃ v : V i, v ≠ 0) {J K : Finset I} (hlt : J < K) :
    ∃ v : ∀ i, V i, HasSupport K v ∧ ¬ HasSupport J v := by
  obtain ⟨i,hi,hj⟩ := Finset.exists_of_ssubset hlt
  obtain ⟨x,hx⟩ := hv i
  refine ⟨Pi.single i x,?_,?_⟩
  · intro j hn
    have h : j ≠ i := fun he ↦ hn (he.symm ▸ hi)
    rw [Pi.single_eq_of_ne h]
  intro h
  exact hx (by simpa only [Pi.single_eq_same] using h i hj)

end BMSZ.Theory.SiegelResidual
