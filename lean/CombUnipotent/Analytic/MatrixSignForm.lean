import CombUnipotent.Analytic.MatrixEigenPhase
import CombUnipotent.Analytic.MatrixCompletion
import CombUnipotent.Analytic.ChainNeutralForm
import CombUnipotent.Analytic.ChainSignAction
import CombUnipotent.Analytic.ChainSignCounts

/-! # Simultaneous string coordinates for any neutral exponential -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting BMSZ.Orbit BMSZ.Orbit.StringSpace
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Orbit.Jordan

theorem matrix_sign_coordinates {ι : Type*} [Fintype ι] [DecidableEq ι] {h e f : Matrix ι ι ℂ} (t
    : Triple h e f) {H : ℕ → Submodule ℂ (ι → ℂ)} (hh : ∀ i, Jordan.Head (Matrix.toLin' e) i (H
    i)) {m : ℕ} (ht : (Matrix.toLin' e) ^ m = 0) :
    ∃ A : ChainSpace H m ≃ₗ[ℂ] (ι → ℂ), (∀ x, (Matrix.toLin' e) (A x) = A (chainShift H m x)) ∧
      ∀ x, Matrix.toLin' (neutralExp (unitData (Matrix ι ι ℂ)) h).val (A x) = A (chainSign H m
      x) := by
  obtain ⟨A, hA, hw⟩ :=
    chain_neutral_basis hh ht ((matrix_chain_triple_iff h e f).mpr t)
  have hmaps :
      (Matrix.toLin' (neutralExp (unitData (Matrix ι ι ℂ)) h).val).comp A.toLinearMap =
        A.toLinearMap.comp (chainSign H m) := by
    apply chain_slot_ext H m
    intro i j v
    change
      Matrix.toLin' (neutralExp (unitData (Matrix ι ι ℂ)) h).val
          (A (chainInclude H m i (slot j v))) =
        A (chainSign H m (chainInclude H m i (slot j v)))
    rw [chain_sign_include]
    rw [map_smul]
    exact matrix_phase_on_string h _ i.val j (hw i j v)
  refine ⟨A, hA, ?_⟩
  intro x
  exact DFunLike.congr_fun hmaps x

theorem matrix_sign_graded_coordinates {ι : Type*} [Fintype ι] [DecidableEq ι] {h e f : Matrix ι ι
    ℂ} (t : Triple h e f) {H : ℕ → Submodule ℂ (ι → ℂ)} (hh : ∀ i, Jordan.Head (Matrix.toLin' e) i
    (H i)) {m : ℕ} (ht : (Matrix.toLin' e) ^ m = 0) :
    ∃ A : ChainSpace H m ≃ₗ[ℂ] (ι → ℂ), (∀ x, (Matrix.toLin' e) (A x) = A (chainShift H m x)) ∧
      (∀ x, Matrix.toLin' h (A x) = A (chainWeight H m x)) ∧ ∀ x, Matrix.toLin' (neutralExp
      (unitData (Matrix ι ι ℂ)) h).val (A x) = A (chainSign H m x) := by
  obtain ⟨A, hA, hw⟩ := chain_neutral_basis hh ht ((matrix_chain_triple_iff h e f).mpr t)
  have hweight : (Matrix.toLin' h).comp A.toLinearMap =
      A.toLinearMap.comp (chainWeight H m) := by
    apply chain_slot_ext H m
    intro i j v
    change Matrix.toLin' h (A (chainInclude H m i (slot j v))) =
      A (chainWeight H m (chainInclude H m i (slot j v)))
    rw [chain_weight_on_slot, map_smul]
    exact hw i j v
  have hsign : (Matrix.toLin' (neutralExp (unitData (Matrix ι ι ℂ)) h).val).comp A.toLinearMap =
      A.toLinearMap.comp (chainSign H m) := by
    apply chain_slot_ext H m
    intro i j v
    change Matrix.toLin' (neutralExp (unitData (Matrix ι ι ℂ)) h).val
        (A (chainInclude H m i (slot j v))) =
      A (chainSign H m (chainInclude H m i (slot j v)))
    rw [chain_sign_include, map_smul]
    exact matrix_phase_on_string h _ i.val j (hw i j v)
  refine ⟨A, hA, ?_, ?_⟩
  · intro x
    exact congrArg (fun L : ChainSpace H m →ₗ[ℂ] (ι → ℂ) => L x) hweight
  · intro x
    exact congrArg (fun L : ChainSpace H m →ₗ[ℂ] (ι → ℂ) => L x) hsign

theorem matrix_sign_slot {ι : Type*} [Fintype ι] [DecidableEq ι] (h : Matrix ι ι ℂ) (H : ℕ →
    Submodule ℂ (ι → ℂ)) (m : ℕ) (A : ChainSpace H m ≃ₗ[ℂ] (ι → ℂ)) (hw : ∀ (i : Fin m) (j : Fin
    (i.val+1)) (v : H i.val), Matrix.toLin' h (A (chainInclude H m i (slot j v))) = (twice j : ℂ)
    • A (chainInclude H m i (slot j v))) (i : Fin m) (j : Fin (i.val+1)) (v : H i.val) :
    Matrix.toLin' (neutralExp (unitData (Matrix ι ι ℂ)) h).val (A (chainInclude H m i (slot j
      v))) = (-1 : ℂ)^i.val • A (chainInclude H m i (slot j v)) := by
  exact matrix_phase_on_string h _ i.val j (hw i j v)

theorem chain_uniform_finite_heads {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ
    V] {H : ℕ → Submodule ℂ V} {m : ℕ} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) (ht : T ^ m
    = 0) (s : ℂ) :
    chainUniform T s ↔ ∀ i : Fin m, H i.val ≠ ⊥ → (-1 : ℂ)^i.val = s := by
  rw [chain_uniform_heads hh s]
  constructor
  · intro h i
    exact h i.val
  · intro h i hHi
    by_cases hi : i < m
    · exact h ⟨i, hi⟩ hHi
    · have hm : m ≤ i := Nat.le_of_not_gt hi
      have hbot : H i = ⊥ := chain_heads_above_bound ht hh hm
      exact False.elim (hHi hbot)

theorem chain_uniform_operator {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {H : ℕ → Submodule ℂ V} {m : ℕ} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) (ht : T ^ m =
    0) (s : ℂ) :
    chainUniform T s ↔ ∀ x, chainSign H m x = s • x := by
  rw [chain_uniform_heads hh s, chain_slot_detects_scalar H m s]
  constructor
  · intro h i
    exact h i.val
  · intro h i hi
    by_cases him : i < m
    · exact h ⟨i, him⟩ hi
    · have hmi : m ≤ i := Nat.le_of_not_lt him
      have hzero : H i = ⊥ := chain_heads_above_bound ht hh hmi
      exact (hi hzero).elim

theorem chain_uniform_transport {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {H : ℕ → Submodule ℂ V} {m : ℕ} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) (ht : T ^ m =
    0) {W : Type*} [AddCommGroup W] [Module ℂ W] (A : ChainSpace H m ≃ₗ[ℂ] W) (Y : Module.End ℂ W)
    (hy : ∀ x, Y (A x) = A (chainSign H m x)) (s : ℂ) :
    (∀ y, Y y = s • y) ↔ chainUniform T s := by
  have h1 : (∀ y, Y y = s • y) ↔ ∀ x, chainSign H m x = s • x := by
    constructor
    · intro h x
      apply A.injective
      calc
        A (chainSign H m x) = Y (A x) := (hy x).symm
        _ = s • A x := h (A x)
        _ = A (s • x) := by simp
    · intro h y
      obtain ⟨x, hx⟩ := A.surjective y
      subst y
      calc
        Y (A x) = A (chainSign H m x) := hy x
        _ = A (s • x) := congrArg A (h x)
        _ = s • A x := by simp
  rw [h1, chain_slot_detects_scalar H m s, chain_uniform_heads hh s]
  constructor
  · intro h i hi
    by_cases him : i < m
    · exact h ⟨i, him⟩ hi
    · exact (hi (chain_heads_above_bound (i := i) ht hh (Nat.le_of_not_gt him))).elim
  · intro h i hi
    exact h i.val hi

theorem matrix_sign_on_row {ι : Type*} [Fintype ι] [DecidableEq ι] (h : Matrix ι ι ℂ) (H : ℕ →
    Submodule ℂ (ι → ℂ)) (m : ℕ) (A : ChainSpace H m ≃ₗ[ℂ] (ι → ℂ)) (hw : ∀ (i : Fin m) (j : Fin
    (i.val+1)) (v : H i.val), Matrix.toLin' h (A (chainInclude H m i (slot j v))) = (twice j : ℂ)
    • A (chainInclude H m i (slot j v))) (i : Fin m) (x : Fin (i.val+1) → H i.val) :
    Matrix.toLin' (neutralExp (unitData (Matrix ι ι ℂ)) h).val (A (chainInclude H m i x)) = (-1
      : ℂ)^i.val • A (chainInclude H m i x) := by
  rw [chain_slot_decomposition i.val x]
  simp only [map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact matrix_phase_on_string h _ i.val j (hw i j (x j))

theorem matrix_sign_conjugation {ι : Type*} [Fintype ι] [DecidableEq ι] (h : Matrix ι ι ℂ) (H : ℕ
    → Submodule ℂ (ι → ℂ)) (m : ℕ) (A : ChainSpace H m ≃ₗ[ℂ] (ι → ℂ)) (hw : ∀ (i : Fin m) (j : Fin
    (i.val+1)) (v : H i.val), Matrix.toLin' h (A (chainInclude H m i (slot j v))) = (twice j : ℂ)
    • A (chainInclude H m i (slot j v))) :
    A.conj (chainSign H m) = Matrix.toLin' (neutralExp (unitData (Matrix ι ι ℂ)) h).val := by
  have hcomp :
      (Matrix.toLin' (neutralExp (unitData (Matrix ι ι ℂ)) h).val).comp
        A.toLinearMap = A.toLinearMap.comp (chainSign H m) := by
    apply chain_slot_ext H m
    intro i j v
    change
      Matrix.toLin' (neutralExp (unitData (Matrix ι ι ℂ)) h).val
        (A (chainInclude H m i (slot j v))) =
      A (chainSign H m (chainInclude H m i (slot j v)))
    rw [matrix_phase_on_string h _ i.val j (hw i j v),
      chain_sign_include, map_smul]
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := A.surjective y
  rw [LinearEquiv.conj_apply_apply, A.symm_apply_apply]
  exact (DFunLike.congr_fun hcomp x).symm

end BMSZ.Counting.Analytic
