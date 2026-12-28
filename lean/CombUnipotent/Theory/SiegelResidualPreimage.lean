import CombUnipotent.Theory.SiegelResidualImageChain

/-! # Pull the coordinate filtration of the quotient back to the principal series -/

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
variable {I : Type} [Fintype I] {V : I → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, TopologicalSpace (V i)]
  {σ : ∀ i, G → V i →L[ℂ] V i}
variable (p : X →L[ℂ] (∀ i, V i))

def layer (J : Finset I) := ((cut V Jᶜ).comp p).ker

theorem layer_iff (J : Finset I) (x : X) :
    x ∈ layer p J ↔ HasSupport J (p x) := cut_compl J (p x)

theorem layer_mono (hv : ∀ i, ∃ v : V i, v ≠ 0) (hp : Function.Surjective p) :
    StrictMono (layer p) := by
  intro J K hlt
  constructor
  · intro x hx
    rw [layer_iff] at hx ⊢
    exact fun i hi ↦ hx i (fun h ↦ hi (hlt.le h))
  intro h
  obtain ⟨v,hs,hn⟩ := separating hv hlt
  obtain ⟨x,rfl⟩ := hp v
  exact hn ((layer_iff p J x).mp (h ((layer_iff p K x).mpr hs)))

theorem layer_chain [∀ i, T2Space (V i)] (hv : ∀ i, ∃ v : V i, v ≠ 0)
    (hp : Function.Surjective p) (he : ∀ g x, p (π g x) = piAct σ g (p x)) :
    Chain π p.ker ⊤ (Fintype.card I) := by
  have hs (J) : Subrepresentation π (layer p J) := by
    refine ⟨ContinuousLinearMap.isClosed_ker _,?_⟩
    intro g x hx
    change cut V Jᶜ (p (π g x)) = 0
    change cut V Jᶜ (p x) = 0 at hx
    rw [he,commute,hx,map_zero]
  have h₁ : layer p ∅ = p.ker := by
    ext x
    rw [layer_iff]
    change HasSupport ∅ (p x) ↔ p x = 0
    exact ⟨fun h ↦ funext fun i ↦ h i (Finset.notMem_empty _),fun h i _ ↦ congrFun h i⟩
  have h₂ : layer p Finset.univ = ⊤ := by
    apply top_unique
    intro x _
    rw [layer_iff]
    exact fun i hi ↦ (hi (Finset.mem_univ i)).elim
  rw [← h₁,← h₂]
  exact indexed _ hs (layer_mono p hv hp)

end BMSZ.Theory.SiegelResidual
