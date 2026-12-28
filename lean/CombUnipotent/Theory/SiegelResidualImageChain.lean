import CombUnipotent.Theory.SiegelResidualCut

/-! # A filtration in the image of the upper injection -/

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
variable (f : (∀ i, V i) →L[ℂ] X)

def stage (J : Finset I) := (f.comp (cut V J)).range

theorem stage_iff (J : Finset I) (y : X) :
    y ∈ stage f J ↔ ∃ v, HasSupport J v ∧ f v = y := by
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨_,support J v,rfl⟩
  rintro ⟨v,hv,rfl⟩
  exact ⟨v,congrArg f (fixed hv)⟩

theorem stage_mono (hv : ∀ i, ∃ v : V i, v ≠ 0) (hf : Function.Injective f) :
    StrictMono (stage f) := by
  intro J K hlt
  constructor
  · intro y hy
    obtain ⟨v,hs,rfl⟩ := (stage_iff f J y).mp hy
    exact (stage_iff f K _).mpr ⟨v,fun i hi ↦ hs i (fun h ↦ hi (hlt.le h)),rfl⟩
  intro h
  obtain ⟨v,hs,hn⟩ := separating hv hlt
  obtain ⟨w,hw,he⟩ := (stage_iff f J _).mp (h ((stage_iff f K _).mpr ⟨v,hs,rfl⟩))
  exact hn ((hf he) ▸ hw)

theorem stage_chain [Fintype I] (hv : ∀ i, ∃ v : V i, v ≠ 0) (hf : Function.Injective f)
    (he : ∀ g x, f (piAct σ g x) = π g (f x)) (hc : ClosedImages (piAct σ) π) :
    Chain π ⊥ f.range (Fintype.card I) := by
  have hi (J) (g x) : (f.comp (cut V J)) (piAct σ g x) = π g ((f.comp (cut V J)) x) := by
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,commute,he]
  have hs (J) : Subrepresentation π (stage f J) := by
    refine ⟨hc _ (hi J),?_⟩
    rintro g _ ⟨x,rfl⟩
    exact ⟨_,hi J g x⟩
  have h₁ : stage f ∅ = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    obtain ⟨v,hs',rfl⟩ := (stage_iff f ∅ _).mp hx
    have hz : v = 0 := funext fun i ↦ hs' i (Finset.notMem_empty _)
    rw [hz,map_zero]
    exact Submodule.zero_mem _
  have h₂ : stage f Finset.univ = f.range := by
    ext y
    rw [stage_iff]
    exact ⟨fun ⟨v,_,he'⟩ ↦ ⟨v,he'⟩,fun ⟨v,he'⟩ ↦
      ⟨v,fun i hi' ↦ (hi' (Finset.mem_univ i)).elim,he'⟩⟩
  rw [← h₁,← h₂]
  exact indexed _ hs (stage_mono f hv hf)

end BMSZ.Theory.SiegelResidual
