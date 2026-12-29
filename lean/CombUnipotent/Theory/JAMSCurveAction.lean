import CombUnipotent.Theory.JAMSOrbitDifferentiation
import CombUnipotent.Theory.JAMSCoverFibres

/-! # The derivative on every element and the exact fixed and stability tests -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting.Analytic
open scoped Matrix.Norms.Operator

theorem curve_jet {f : Family} {n : ℕ} (x : f.Lie n) (u : f.U n) :
    FiniteJet (curve x u) (ι ℂ x * u - u * ι ℂ x) := by
  exact enveloping_induction (fun z ↦ FiniteJet (curve x z) (ι ℂ x * z - z * ι ℂ x)) (curve_const x) (curve_gen x) (curve_add x) (curve_mul x) u

theorem invariants_iff {f : Family} {n : ℕ} (u : f.U n) :
    u ∈ f.invariants n ↔ ∀ a : f.U n ≃ₐ[ℂ] f.U n, Adjoint a → a u = u := by
  constructor
  · intro hu a ha
    obtain ⟨g, rfl⟩ := (adjoint_iff a).mp ha
    exact hu g
  · intro h g
    exact h (f.fullAction n g) (fullAction_adjoint g)

theorem stable_iff {f : Family} {n : ℕ} (I : TwoSidedIdeal (f.U n)) :
    (∀ a : f.U n ≃ₐ[ℂ] f.U n, Adjoint a → ∀ x ∈ I, a x ∈ I) ↔ ∀ g : f.fullGroup n, ∀ x ∈ I,
      f.fullAction n g x ∈ I := by
  constructor
  · intro h g x hx
    exact h (f.fullAction n g) (fullAction_adjoint g) x hx
  · intro h a ha x hx
    rcases (adjoint_iff a).mp ha with ⟨g, rfl⟩
    exact h g x hx

theorem covered_adjoint_iff {n : ℕ} (a : Family.linear.U n ≃ₐ[ℂ] Family.linear.U n) :
    Adjoint a ↔ ∃ g : detCover n, coveredAction n g = a := by
  rw [adjoint_iff]
  change a ∈ Set.range (Family.linear.fullAction n) ↔ a ∈ Set.range (coveredAction n)
  rw [cover_range]

end BMSZ.Theory.Paper.JAMS.Family
