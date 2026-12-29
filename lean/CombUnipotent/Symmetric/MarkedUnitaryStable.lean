import CombUnipotent.Symmetric.MarkedLinearStable
import CombUnipotent.Symmetric.MarkedUnitaryLie
import CombUnipotent.Symmetric.MarkedHermitianSigns

/-! # Stability under the negative adjoint detects the Hermitian line pairs -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Standard BMSZ.TypeA.Induction
open scoped ComplexConjugate

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ}
  (B : Basis (Fin n) ℂ V) (X : UnitaryData V)

theorem form_ext {v w : V} (he : ∀ i, X.form.B v (B i) = X.form.B w (B i)) : v = w := by
  have hl : X.form.left v = X.form.left w := by
    apply B.ext
    intro i
    change X.form.B (B i) v = X.form.B (B i) w
    rw [← X.form.herm, he, X.form.herm]
  apply Isometry.ext_left X.regular
  intro y
  rw [← X.form.herm, ← X.form.herm y w]
  exact congrArg _ (DFunLike.congr_fun hl y)

theorem exists_pair (i : Fin n) : ∃ j, X.form.B (B i) (B j) ≠ 0 := by
  by_contra! h
  exact B.ne_zero i (form_ext B X (fun j ↦ (h j).trans (X.form.zero_left _).symm))

theorem unique_pair (hs : (unitaryConjugation X).Stable (diagonalLie B))
    {i j k : Fin n} (hj : X.form.B (B i) (B j) ≠ 0)
    (hk : X.form.B (B i) (B k) ≠ 0) : j = k := by
  have hd : adj X (proj B j) ∈ diagonalLie B := by
    have hn : -(adj X (proj B j)) ∈ diagonalLie B := hs _ (proj_mem B j)
    exact neg_mem_iff.mp hn
  obtain ⟨c, hc⟩ := (mem_diagonal _ _).mp hd i
  have e := adj_apply X (proj B j) (B i) (B j)
  rw [hc, X.form.smul, proj_self] at e
  have hc1 := mul_right_cancel₀ hj (e.trans (one_mul _).symm)
  by_contra h
  have e' := adj_apply X (proj B j) (B i) (B k)
  have h0 : proj B j (B k) = 0 := by simp [proj_apply, B.repr_self_apply, Ne.symm h]
  rw [hc, hc1, one_smul, h0, X.form.zero_right] at e'
  exact hk e'

theorem unitary_adapted (hs : (unitaryConjugation X).Stable (diagonalLie B)) :
    ∃ (x : Marked n) (h : x.UnitaryFrame X B), h.signed = x := by
  choose p hp using exists_pair B X
  have flip {i j} (h : X.form.B (B i) (B j) ≠ 0) : X.form.B (B j) (B i) ≠ 0 :=
    fun e ↦ h (X.form.swap_zero e)
  have ht : Function.Involutive p := fun i ↦ unique_pair B X hs (hp (p i)) (flip (hp i))
  have hf : (unmarked p ht).UnitaryFrame X B := by
    intro i j
    change X.form.B (B i) (B j) ≠ 0 ↔ i = p j
    exact ⟨fun e ↦ unique_pair B X hs (flip e) (hp j), fun e ↦ e.symm ▸ flip (hp j)⟩
  exact ⟨hf.signed, hf.signed_frame, rfl⟩

theorem unitary_stable {x : Marked n} (h : x.UnitaryFrame X B) :
    (unitaryConjugation X).Stable (diagonalLie B) := by
  intro a ha
  have hd : adj X a ∈ diagonalLie B := by
    intro i
    obtain ⟨c, hc⟩ := (mem_diagonal B _).mp ha (x.partner i)
    refine ⟨conj c, form_ext B X ?_⟩
    intro j
    rw [adj_apply, X.form.smul]
    by_cases eq : j = x.partner i
    · rw [eq, hc, X.form.smul_right]
    obtain ⟨d, hd⟩ := (mem_diagonal B _).mp ha j
    have hz : X.form.B (B i) (B j) = 0 :=
      X.form.swap_zero (not_ne_iff.mp (mt (h j i).mp eq))
    rw [hd, X.form.smul_right, hz, mul_zero, mul_zero]
  exact (diagonalLie B).neg_mem hd

theorem unitary_stable_iff :
    (unitaryConjugation X).Stable (diagonalLie B) ↔
      ∃ (x : Marked n) (h : x.UnitaryFrame X B), h.signed = x :=
  ⟨unitary_adapted B X, fun ⟨_, h, _⟩ ↦ unitary_stable B X h⟩

end BMSZ.Counting.Symmetric.Marked.Cartan
