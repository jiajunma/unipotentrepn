import CombUnipotent.Theory.SiegelResidualLength

/-! # Strict filtrations in a short exact sequence of topological representations -/

noncomputable section

namespace BMSZ.Theory.SiegelLength
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelResidual
variable {G X Y Z : Type}
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
  {π : G → X →L[ℂ] X} {τ : G → Y →L[ℂ] Y} {ρ : G → Z →L[ℂ] Z}
  {M N : Submodule ℂ X}
  {p : X →L[ℂ] Y} {i : Z →L[ℂ] X}

/-- The only closed-image property required of the quotient. -/
def Images (π : G → X →L[ℂ] X) (p : X →L[ℂ] Y) : Prop :=
  ∀ M, Subrepresentation π M → IsClosed (M.map p.toLinearMap : Set Y)

theorem image (h : Images π p) (he : ∀ g x, p (π g x) = τ g (p x))
    (hM : Subrepresentation π M) : Subrepresentation τ (M.map p.toLinearMap) := by
  refine ⟨h M hM,?_⟩
  rintro g _ ⟨x,hx,rfl⟩
  exact ⟨π g x,hM.2 g x hx,he g x⟩

theorem preimage (he : ∀ g z, i (ρ g z) = π g (i z)) (hM : Subrepresentation π M) :
    Subrepresentation ρ (M.comap i.toLinearMap) := by
  refine ⟨hM.1.preimage i.continuous,fun g z hz ↦ ?_⟩
  change i (ρ g z) ∈ M
  rw [he]
  exact hM.2 g _ hz

theorem strict (hk : ∀ x, p x = 0 → ∃ z, i z = x) (h : M < N) :
    M.map p.toLinearMap ≠ N.map p.toLinearMap ∨
      M.comap i.toLinearMap ≠ N.comap i.toLinearMap := by
  by_contra! e
  apply h.not_ge
  intro x hx
  obtain ⟨y,hy,he⟩ := Submodule.mem_map.mp (show p x ∈ M.map p.toLinearMap by
    rw [e.1]
    exact ⟨x,hx,rfl⟩)
  change p y = p x at he
  obtain ⟨z,hz⟩ := hk (x-y) (by rw [map_sub,he,sub_self])
  have hm : z ∈ M.comap i.toLinearMap := by
    rw [e.2]
    change i z ∈ N
    rw [hz]
    exact N.sub_mem hx (h.le hy)
  change i z ∈ M at hm
  rw [hz] at hm
  simpa using M.add_mem hm hy

theorem extend {n : ℕ} (h : Chain π ⊥ M n) (hN : Subrepresentation π N) (he : M ≤ N) :
    ∃ u, Chain π ⊥ N u ∧ n ≤ u ∧ (M ≠ N → n < u) := by
  rcases he.eq_or_lt with rfl|h'
  · exact ⟨n,h,le_rfl,fun a ↦ (a rfl).elim⟩
  exact ⟨n+1,h.step h' hN,by omega,fun _ ↦ by omega⟩

end BMSZ.Theory.SiegelLength
