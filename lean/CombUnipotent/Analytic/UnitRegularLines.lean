import CombUnipotent.Analytic.UnitGeometry
import CombUnipotent.Analytic.RegularActions
import CombUnipotent.Analytic.UnitConjugation
import CombUnipotent.Analytic.UnitLines
import CombUnipotent.Analytic.UnitLocal

/-! # Action of conjugation in the regular module and paths on nonsingular lines -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie

theorem regular_action_conjugation {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (u : Rˣ) (x v : R) :
    unitAdj R u (leftOp x v) = leftOp (unitAdj R u x) (unitAdj R u v) ∧ unitAdj R u (rightOp x v) = rightOp (unitAdj R u x) (unitAdj R u v) := by
  exact ⟨unit_conjugate_product u x v, unit_conjugate_product u v x⟩

theorem regular_nilpotent_iff {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (x : R) :
    IsNilpotent (leftOp x) ↔ IsNilpotent x := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h := congrArg (fun f : R →L[ℂ] R => f 1) hn
    change (leftOp x ^ n) 1 = 0 at h
    rw [leftOp_pow, mul_one] at h
    exact h
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    apply ContinuousLinearMap.ext
    intro v
    change (leftOp x ^ n) v = 0
    rw [leftOp_pow, hn, zero_mul]

theorem regular_line_endpoints {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (u : Rˣ) :
    (0 : ℂ) ∉ singularParameters (1 - (u:R)) ∧ (1 : ℂ) ∉ singularParameters (1 - (u:R)) := by
  constructor
  · simp [singularParameters]
  · simp only [singularParameters, Set.mem_setOf_eq, not_not, one_smul]
    rw [sub_sub_cancel]
    exact u.isUnit

theorem regular_line_join {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (u : Rˣ)
    (hp : IsPathConnected (singularParameters (1 - (u:R)))ᶜ) :
    JoinedIn {x : R | IsUnit x} 1 (u:R) := by
  classical
  have h0 : (0 : ℂ) ∈ (singularParameters (1 - (u : R)))ᶜ := by
    simp [singularParameters]
  have h1 : (1 : ℂ) ∈ (singularParameters (1 - (u : R)))ᶜ := by
    simp [singularParameters, u.isUnit]
  have hcont : ContinuousOn (fun z : ℂ => (1 : R) - z • (1 - (u : R))) ((singularParameters (1 - (u : R)))ᶜ) :=
    (continuous_const.sub (continuous_id.smul continuous_const)).continuousOn
  have hsub : (fun z : ℂ => (1 : R) - z • (1 - (u : R))) '' (singularParameters (1 - (u : R)))ᶜ ⊆ {y : R | IsUnit y} := by
    rintro y ⟨z, hz, rfl⟩
    exact not_not.mp hz
  have hj := (hp.joinedIn 0 h0 1 h1).map hcont
  simpa using hj.mono hsub

end BMSZ.Counting.Analytic
