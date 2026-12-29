import CombUnipotent.Analytic.ChainEquivalence

/-! # Completion of a specified nilpotent to a triple -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan BMSZ.Orbit.StringSpace
attribute [local instance 100] LieRing.ofAssociativeRing

theorem chain_conjugate_shift {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {H
    : ℕ → Submodule ℂ V} {m : ℕ} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) (ht : T ^ m = 0)
    :
    (chainEquiv hh ht).conj (chainShift H m) = T := by
  apply LinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := (chainEquiv hh ht).surjective v
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  exact (chain_shift_transport hh x).symm

theorem chain_completed_triple {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {H : ℕ → Submodule ℂ V} {m : ℕ} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) (ht : T ^ m =
    0) :
    Triple (chainGrading hh ht) T (chainLowering hh ht) := by
  have hshift : (chainEquiv hh ht).conj (chainShift H m) = T := by
    apply LinearMap.ext
    intro v
    obtain ⟨x, rfl⟩ := (chainEquiv hh ht).surjective v
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    exact (chain_shift_transport hh x).symm
  have h := chain_conjugate_triple (chainEquiv hh ht) (chain_triple H m)
  rw [hshift] at h
  exact h

theorem nilpotent_has_triple {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T
    : Module.End ℂ V} (hn : IsNilpotent T) :
    ∃ h f : Module.End ℂ V, Triple h T f := by
  obtain ⟨m, ht⟩ := hn
  choose H hh using fun i => Jordan.exists_head T i
  have hshift : (chainEquiv hh ht).conj (chainShift H m) = T := by
    apply LinearMap.ext
    intro v
    obtain ⟨x, hx⟩ := (chainEquiv hh ht).surjective v
    rw [← hx]
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    exact (chain_shift_transport hh x).symm
  refine ⟨(chainEquiv hh ht).conj (chainWeight H m),
    (chainEquiv hh ht).conj (chainDown H m), ?_⟩
  have htriple := chain_conjugate_triple (chainEquiv hh ht) (chain_triple H m)
  rw [hshift] at htriple
  exact htriple

theorem chain_inverse_shift {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {H :
    ℕ → Submodule ℂ V} {m : ℕ} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) (ht : T ^ m = 0) (v
    : V) :
    (chainEquiv hh ht).symm (T v) = chainShift H m ((chainEquiv hh ht).symm v) := by
  apply (chainEquiv hh ht).injective
  rw [LinearEquiv.apply_symm_apply]
  change T v = chainSynthesis H m T (chainShift H m ((chainEquiv hh ht).symm v))
  rw [← chain_shift_transport hh ((chainEquiv hh ht).symm v)]
  change T v = T ((chainEquiv hh ht) ((chainEquiv hh ht).symm v))
  rw [(chainEquiv hh ht).apply_symm_apply]

theorem chain_inverse_power {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {H :
    ℕ → Submodule ℂ V} {m : ℕ} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) (ht : T ^ m = 0) (v
    : V) (k : ℕ) :
    (chainEquiv hh ht).symm ((T ^ k) v) = (chainShift H m ^ k) ((chainEquiv hh ht).symm v) := by
  obtain ⟨x, hx⟩ := (chainEquiv hh ht).surjective v
  subst v
  apply (chainEquiv hh ht).injective
  simp only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  exact chain_synthesis_commutes_power hh k x

theorem chain_inverse_slot {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {H :
    ℕ → Submodule ℂ V} {m : ℕ} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) (ht : T ^ m = 0) (i
    : Fin m) (j : Fin (i.val+1)) (v : H i.val) :
    (chainEquiv hh ht).symm ((T ^ j.rev.val) v.val) = chainInclude H m i (slot j v) := by
  rw [← chain_synthesis_power (H := H) (m := m) T i j v]
  exact (chainEquiv hh ht).symm_apply_apply _

theorem chain_grading_power {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {H :
    ℕ → Submodule ℂ V} {m : ℕ} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) (ht : T ^ m = 0) (i
    : Fin m) (j : Fin (i.val+1)) (v : H i.val) :
    chainGrading hh ht ((T ^ j.rev.val) v.val) = (twice j : ℂ) • ((T ^ j.rev.val) v.val) := by
  have he : chainEquiv hh ht (chainInclude H m i (slot j v)) =
      (T ^ j.rev.val) v.val := chain_synthesis_power T i j v
  have hg : chainGrading hh ht (chainEquiv hh ht (chainInclude H m i (slot j v))) =
      (twice j : ℂ) • chainEquiv hh ht (chainInclude H m i (slot j v)) := by
    simp only [chainGrading, LinearEquiv.conj_apply_apply,
      LinearEquiv.symm_apply_apply, chain_weight_on_slot, map_smul]
  rw [he] at hg
  exact hg

theorem chain_grading_head {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {H :
    ℕ → Submodule ℂ V} {m : ℕ} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) (ht : T ^ m = 0) (i
    : Fin m) (v : H i.val) :
    chainGrading hh ht v.val = -(i.val : ℂ) • v.val := by
  have he : chainEquiv hh ht (chainInclude H m i (slot (Fin.last i.val) v)) = v.val := by
    exact chain_synthesis_head T i v
  have htwice : (twice (Fin.last i.val) : ℂ) = -(i.val : ℂ) := by
    unfold twice
    simp only [Fin.val_last]
    push_cast
    ring
  rw [← he]
  unfold chainGrading
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply,
    chain_weight_on_slot, map_smul, htwice]

theorem chain_lowering_row {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {H :
    ℕ → Submodule ℂ V} {m : ℕ} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) (ht : T ^ m = 0) (i
    : Fin m) (x : Fin (i.val+1) → H i.val) :
    chainLowering hh ht (chainEquiv hh ht (chainInclude H m i x)) = chainEquiv hh ht
      (chainInclude H m i (lowering i.val x)) := by
  simp only [chainLowering, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply,
    chain_down_include]

theorem chain_grading_coordinates {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ
    V] {H : ℕ → Submodule ℂ V} {m : ℕ} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) (ht : T ^ m
    = 0) (x : ChainSpace H m) :
    (chainEquiv hh ht).symm (chainGrading hh ht (chainEquiv hh ht x)) = chainWeight H m x := by
  unfold chainGrading
  rw [LinearEquiv.conj_apply_apply]
  simp

end BMSZ.Counting.Analytic
