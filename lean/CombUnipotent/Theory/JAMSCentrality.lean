import CombUnipotent.Theory.JAMSCurveAction
import CombUnipotent.Theory.JAMSSeparation

/-! # Centrality of all fixed elements in the full enveloping algebra -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting.Analytic
open scoped Matrix.Norms.Operator

theorem fixed_central {f : Family} {n : ℕ} {u : f.U n} (hu : u ∈ f.invariants n) :
    u ∈ Subalgebra.center ℂ (f.U n) := by
  apply central_of_generators u
  intro x
  exact sub_eq_zero.mp (jet_constant (v := u) (curve_jet x u) (fun t ↦ hu (expPath x t)))

theorem curve_central_zero {f : Family} {n : ℕ} (x : f.Lie n) {u : f.U n} (hu : u ∈
    Subalgebra.center ℂ (f.U n)) :
    FiniteJet (curve x u) 0 := by
  have h := curve_jet x u
  rw [sub_eq_zero.mpr ((Subalgebra.mem_center_iff.mp hu) (ι ℂ x))] at h
  exact h

theorem constant_from_translates {V : Type} [AddCommGroup V] [Module ℂ V] {p : ℂ → V} (hp : ∀ s,
    FiniteJet (fun t ↦ p (s + t)) 0) (t : ℂ) :
    p t = p 0 := by exact dual_const (p := p) (jet_translate_zero (p := p) hp) t

end BMSZ.Theory.Paper.JAMS.Family
