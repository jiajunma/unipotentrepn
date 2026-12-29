import CombUnipotent.Symmetric.MarkedRootSumModel
import CombUnipotent.Symmetric.MarkedCircleCoordinates
import CombUnipotent.Symmetric.MarkedOrderWeight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Pointwise formulas for positive root sums -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ BMSZ.Counting BMSZ.Counting.Symmetric BMSZ.Counting.Symmetric.Marked
open scoped ComplexConjugate
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Classical

theorem sum_positives {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ} (B : Basis (Fin n) ℂ V)
    (a : Equiv.Perm (Fin n)) {A : Type*} [AddCommMonoid A] (F : Dual ℂ (diagonalLie B) → A) :
    (∑ α ∈ positives B a, F α) = ∑ i, ∑ j, if a i < a j then F (root B i j) else 0 := by
  classical
  have hinj :
      ∀ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ a p.1 < a p.2),
        ∀ q ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ a p.1 < a p.2),
          root B p.1 p.2 = root B q.1 q.2 → p = q := by
    intro p hp q hq h
    have hp' : a p.1 < a p.2 := (Finset.mem_filter.mp hp).2
    have hne : p.1 ≠ p.2 := by
      intro e
      exact (ne_of_lt hp') (congrArg (fun x ↦ a x) e)
    obtain ⟨h1, h2⟩ := root_injective B hne h
    exact Prod.ext h1 h2
  unfold positives
  rw [Finset.sum_image hinj]
  simp only [Finset.sum_filter, Fintype.sum_prod_type]

theorem root_axis_entry {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ} (B : Basis (Fin n) ℂ V)
    (i j k : Fin n) :
    root B i j (basisAxis B k) = (rootEntry i j k : ℂ) := by
  rw [root_apply, coordinate_axis, coordinate_axis]
  by_cases hi : i = k <;> by_cases hj : j = k <;> simp [rootEntry, hi, hj]

theorem rootCorrection_terms {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (B : Basis (Fin n) ℂ V) (a : Equiv.Perm (Fin n)) (T : Submodule ℂ (End ℂ V))
    (C : Dual ℂ (diagonalLie B) → Prop) :
    rootCorrection B a T C = ∑ α ∈ positives B a, correctionTerm B T C α := by
  unfold rootCorrection correctionTerm
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]

theorem half_root_axis {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ} (B : Basis (Fin n) ℂ V)
    (i j k : Fin n) (m : ℤ) (hr : root B i j (basisAxis B k) = (rootEntry i j k : ℂ)) :
    (((m : ℂ) / 2) • root B i j) (basisAxis B k) = ((m * rootEntry i j k : ℤ) : ℂ) / 2 := by
  rw [LinearMap.smul_apply, smul_eq_mul, hr, Int.cast_mul, div_mul_eq_mul_div]

theorem delta2_div_two {n : ℕ} (x : Marked n) (u : Bool) (a : Equiv.Perm (Fin n))
    (C : Fin n → Fin n → Prop) (k : Fin n) :
    (∑ i, ∑ j, ((x.rootCoeff u a C i j * rootEntry i j k : ℤ) : ℂ) / 2) = (x.delta2 u a C k : ℂ) / 2 := by
  simp only [Marked.delta2, Int.cast_sum, Finset.sum_div]

theorem correctionTerm_pair {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (B : Basis (Fin n) ℂ V) (a : Equiv.Perm (Fin n)) (T : Submodule ℂ (End ℂ V))
    (C : Dual ℂ (diagonalLie B) → Prop) (x : Marked n) (u : Bool) (i j : Fin n)
    (hc : i ≠ j → ((corootMap B (root B i j)).val ∈ T ↔ x.imaginary u i j)) :
    (if a i < a j then correctionTerm B T C (root B i j) else 0) =
      ((x.rootCoeff u a (fun r s ↦ C (root B r s)) i j : ℂ) / 2) • root B i j := by
  by_cases h : a i < a j
  · have hij : i ≠ j := fun e ↦ h.ne (congrArg a e)
    by_cases him : x.imaginary u i j
    · have hT : (corootMap B (root B i j)).val ∈ T := (hc hij).mpr him
      by_cases hC : C (root B i j)
      · have hs : (2 : ℂ)⁻¹ - 1 = (-1 : ℂ) / 2 := by norm_num
        have hkey :
            (2 : ℂ)⁻¹ • root B i j - root B i j =
              ((-1 : ℂ) / 2) • root B i j := by
          calc
            (2 : ℂ)⁻¹ • root B i j - root B i j =
                ((2 : ℂ)⁻¹ - 1) • root B i j := by
                  rw [sub_smul, one_smul]
            _ = ((-1 : ℂ) / 2) • root B i j := by rw [hs]
        simpa [correctionTerm, Marked.rootCoeff, Marked.positive, h, him, hC, hT] using hkey
      · have hkey :
            (2 : ℂ)⁻¹ • root B i j = ((1 : ℂ) / 2) • root B i j := by
          rw [one_div]
        simpa [correctionTerm, Marked.rootCoeff, Marked.positive, h, him, hC, hT, one_div] using hkey
    · have hT : ¬ ((corootMap B (root B i j)).val ∈ T) :=
        fun hM ↦ him ((hc hij).mp hM)
      simp [correctionTerm, Marked.rootCoeff, Marked.positive, h, him, hT]
  · simp [h, Marked.rootCoeff, Marked.positive]

theorem imaginary_coroot_iff {G : Type*} [Group G] [TopologicalSpace G] {V : Type*}
    [AddCommGroup V] [Module ℂ V] {n : ℕ} (B : Basis (Fin n) ℂ V) {ρ : G →* V ≃ₗ[ℂ] V}
    {φ : G →* ℂ} {K : Subgroup G} {x : Marked n} {u : Bool} (h : CircleCoordinates ρ φ K B x u)
    {i j : Fin n} (hij : i ≠ j) :
    (corootMap B (root B i j)).val ∈ complexTangent ρ φ K ↔ x.imaginary u i j := by
  rw [corootMap_root B i j]
  exact h.coroot_mem_iff hij

theorem shifted_weight_of_axes {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (B : Basis (Fin n) ℂ V) (a : Equiv.Perm (Fin n)) (x : Marked n) (u : Bool)
    (C : Fin n → Fin n → Prop) (w ν : Fin n → ℤ) (δ : Dual ℂ (diagonalLie B))
    (hδ : ∀ i, δ (basisAxis B i) = (x.delta2 u a C i : ℂ) / 2) :
    xiDual B a (abstractWeight (fun i ↦ (w i : ℂ) / 2 + (ν i : ℂ))) + δ =
      weight B (fun i ↦ (x.actualWeight u C w a ν i : ℂ) / 2) := by
  rw [xi_weight B a]
  apply weight_ext B
  intro i
  simp only [LinearMap.add_apply, weight_axis, Function.comp_apply, hδ]
  rw [x.actual_apply]
  push_cast
  ring

theorem evaluate_half_weight {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (B : Basis (Fin n) ℂ V) (w : Fin n → ℤ) (γ : Dual ℂ (diagonalLie B))
    (hγ : γ = weight B (fun i ↦ (w i : ℂ) / 2)) (d : diagonalLie B) :
    γ d = (∑ i, (w i : ℂ) * coordinate B i d) / 2 := by
  rw [hγ, weight_apply B, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  exact div_mul_eq_mul_div _ _ _

end BMSZ.Counting.Symmetric.Marked.Cartan
