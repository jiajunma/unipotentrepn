import Mathlib.Algebra.Lie.Sl2
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-! # Opposite roots and their finite strings of weights -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Highest
open Module

theorem diagonal_root {n : ℕ} {A : Type} [Ring A] (X : Fin n → Fin n → A)
    (hr : ∀ a b i j, X a b * X i j - X i j * X a b =
      (if b = i then X a j else 0) - (if j = a then X i b else 0))
    (k i j : Fin n) :
    X k k * X i j - X i j * X k k = (if k = i then X i j else 0) - (if k = j then X i j else 0) := by
  rw [hr k k i j]
  by_cases hi : k = i
  · subst i
    by_cases hj : k = j
    · subst j
      simp
    · simp [hj, Ne.symm hj]
  · by_cases hj : k = j
    · subst j
      simp [hi]
    · simp [hi, hj, Ne.symm hj]

theorem primitive_difference {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H E F : Module.End ℂ V) (v : V) (μ : ℂ) (hv : v ≠ 0) (hd : H v = μ • v) (hu : E v = 0)
    (hb : E * F - F * E = H) (he : H * E - E * H = E + E) (hf : H * F - F * H = -(F + F)) :
    ∃ m : ℕ, μ = m := by
  by_cases hH : H = 0
  · refine ⟨0, ?_⟩
    rw [hH, LinearMap.zero_apply] at hd
    simpa using (smul_eq_zero.mp hd.symm).resolve_right hv
  · letI : LieRing (Module.End ℂ V) := by
      apply LieRing.ofAssociativeRing
    have t : IsSl2Triple H E F := by
      refine ⟨hH, ?_, ?_, ?_⟩
      · exact hb
      · rw [two_smul]
        exact he
      · rw [two_smul]
        exact hf
    have p : t.HasPrimitiveVectorWith v μ := ⟨hv, hd, hu⟩
    exact p.exists_nat

theorem diagonal_difference {V : Type} [AddCommGroup V] [Module ℂ V] (H K : Module.End ℂ V)
    (v : V) (a b : ℂ) (ha : H v = a • v) (hb : K v = b • v) :
    (H - K) v = (a - b) • v := by
  rw [LinearMap.sub_apply, ha, hb, sub_smul]

theorem trace_restrict {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (H : Fin n → Module.End ℂ V) (p : Submodule ℂ V) (hp : ∀ k, ∀ v ∈ p, H k v ∈ p)
    (hz : ∀ v, (∑ k, H k v) = 0) (v : p) :
    ∑ k, (H k).restrict (hp k) v = 0 := by
  apply Subtype.ext
  change p.subtype (∑ k, (H k).restrict (hp k) v) = (0 : V)
  rw [map_sum]
  exact hz v.val

end BMSZ.Theory.Paper.JAMS.Highest
