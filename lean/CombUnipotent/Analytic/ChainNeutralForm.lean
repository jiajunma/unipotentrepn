import CombUnipotent.Analytic.ChainCompletion
import CombUnipotent.Analytic.ChainRankProfile

/-! # The neutral operator of an arbitrary completion -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan BMSZ.Orbit.StringSpace
attribute [local instance 100] LieRing.ofAssociativeRing

theorem chain_triple_iff_nilpotent {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ
    V] (T : Module.End ℂ V) :
    (∃ p f, Triple p T f) ↔ IsNilpotent T := by
  constructor
  · rintro ⟨p, f, t⟩
    exact chain_raising_nilpotent t
  · intro hT
    exact nilpotent_has_triple hT

theorem chain_shift_profile {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {H :
    ℕ → Submodule ℂ V} {m : ℕ} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) (ht : T ^ m = 0) (k
    : ℕ) :
    powerRank (chainShift H m) k = powerRank T k := by
  exact Jordan.ranks_of_similar (f := chainEquiv hh ht) (T := chainShift H m) (U := T) (fun x ↦ chain_shift_transport hh x) k

theorem chain_neutral_form {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {H :
    ℕ → Submodule ℂ V} {m : ℕ} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) (ht : T ^ m = 0) {W
    : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] {p E f : Module.End ℂ W} (t :
    Triple p E f) (hr : ∀ k, powerRank T k = powerRank E k) :
    ∃ A : ChainSpace H m ≃ₗ[ℂ] W, (∀ x, E (A x) = A (chainShift H m x)) ∧ ∀ x, p (A x) = A
      (chainWeight H m x) := by
  have hz : ∀ k, powerRank (chainShift H m) k = powerRank T k := fun k ↦
    Jordan.ranks_of_similar (f := chainEquiv hh ht) (T := chainShift H m) (U := T)
      (fun x ↦ chain_shift_transport hh x) k
  exact chain_neutral_comparison (chain_triple H m) t (fun k ↦ (hz k).trans (hr k))

theorem chain_neutral_basis {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {H :
    ℕ → Submodule ℂ V} {m : ℕ} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) (ht : T ^ m = 0) {p
    f : Module.End ℂ V} (t : Triple p T f) :
    ∃ A : ChainSpace H m ≃ₗ[ℂ] V, (∀ x, T (A x) = A (chainShift H m x)) ∧ ∀ (i : Fin m) (j : Fin
      (i.val+1)) (v : H i.val), p (A (chainInclude H m i (slot j v))) = (twice j : ℂ) • A
      (chainInclude H m i (slot j v)) := by
  have hz : ∀ k, powerRank (chainShift H m) k = powerRank T k := fun k ↦
    Jordan.ranks_of_similar (f := chainEquiv hh ht) (T := chainShift H m) (U := T)
      (fun x ↦ chain_shift_transport hh x) k
  obtain ⟨A, hA, hweight⟩ := chain_neutral_comparison (chain_triple H m) t hz
  refine ⟨A, hA, ?_⟩
  intro i j v
  rw [hweight (chainInclude H m i (slot j v)), chain_weight_on_slot]
  simp

theorem chain_grading_compare {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {H
    : ℕ → Submodule ℂ V} {m : ℕ} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) (ht : T ^ m = 0)
    {p f : Module.End ℂ V} (t : Triple p T f) :
    ∃ A : V ≃ₗ[ℂ] V, (∀ x, T (A x) = A (T x)) ∧ ∀ x, p (A x) = A (chainGrading hh ht x) := by
  exact chain_neutral_comparison (chain_completed_triple hh ht) t (fun _ ↦ rfl)

theorem chain_grading_initial_weight {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional
    ℂ V] {H : ℕ → Submodule ℂ V} {m : ℕ} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) (ht : T ^
    m = 0) {p f : Module.End ℂ V} (t : Triple p T f) :
    ∃ A : V ≃ₗ[ℂ] V, (∀ x, T (A x) = A (T x)) ∧ ∀ (i : Fin m) (v : H i.val), p (A v.val) =
      -(i.val : ℂ) • A v.val := by
  obtain ⟨A, hA, hP⟩ := chain_neutral_comparison (chain_completed_triple hh ht) t (fun _ => rfl)
  refine ⟨A, hA, ?_⟩
  intro i v
  rw [hP v.val, chain_grading_head hh ht i v, map_smul]

theorem chain_grading_rise {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {H :
    ℕ → Submodule ℂ V} {m : ℕ} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) (ht : T ^ m = 0) (i
    : Fin m) (v : H i.val) (j : ℕ) :
    chainGrading hh ht ((T ^ j) v.val) = (2 * (j : ℂ) - (i.val : ℂ)) • (T ^ j) v.val := by
  have h := chain_power_weights (chain_completed_triple hh ht) j v.val
  rw [chain_grading_head hh ht i v, map_smul] at h
  rw [sub_eq_iff_eq_add, ← add_smul] at h
  rw [h, mul_comm (2 : ℂ) (j : ℂ), sub_eq_add_neg]

theorem chain_triple_uniform_bound {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ
    V] {p T f : Module.End ℂ V} (t : Triple p T f) :
    T ^ finrank ℂ V = 0 ∧ f ^ finrank ℂ V = 0 := by
  exact ⟨chain_vanish_at_dimension (chain_raising_nilpotent t), chain_vanish_at_dimension (chain_lowering_nilpotent t)⟩

end BMSZ.Counting.Analytic
