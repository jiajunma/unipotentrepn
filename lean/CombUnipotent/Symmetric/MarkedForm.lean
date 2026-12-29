import CombUnipotent.Symmetric.MarkedWeightMap

/-! # The real form in numbered coordinates and in hyperbolic coordinates

The same conjugation calculation handles a torus and its Lie algebra.
The operation σ is inversion for eigenvalues and negation for velocities.
-/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Equiv Sum Wreath.TypeD.Lines
open scoped Classical ComplexConjugate

variable {n t s r : ℕ} {A : Type} {u : Bool}

def realForm (x : Marked n) (u : Bool) (σ : ℂ → ℂ) (z : Fin n → ℂ) : Prop :=
  ∀ i, z (x.partner i) = if u then σ (conj (z i)) else conj (z i)

namespace Layout

variable {x : Marked n} (e : x.Layout u t s r A) (σ : ℂ → ℂ)

def toggle (b : Bool) (v : ℂ) := if b then σ v else v

def onAxes (z : Fin n → ℂ) (j : Axes t s r A) :=
  toggle σ (dual u j) (z (e.letter j))

def onLetters (v : Axes t s r A → ℂ) (i : Fin n) :=
  toggle σ (dual u (e.letter.symm i)) (v (e.letter.symm i))

theorem onLetters_apply (v : Axes t s r A → ℂ) (j : Axes t s r A) :
    e.onLetters σ v (e.letter j) = toggle σ (dual u j) (v j) := by simp [onLetters]

theorem onAxes_onLetters (hσ : Function.Involutive σ) (v : Axes t s r A → ℂ) :
    e.onAxes σ (e.onLetters σ v) = v := by
  funext j
  rw [onAxes, onLetters_apply]
  cases dual u j
  · rfl
  · exact hσ _

theorem onLetters_onAxes (hσ : Function.Involutive σ) (z : Fin n → ℂ) :
    e.onLetters σ (e.onAxes σ z) = z := by
  funext i
  obtain ⟨j, rfl⟩ := e.letter.surjective i
  rw [onLetters_apply, onAxes]
  cases dual u j
  · rfl
  · exact hσ _

def axesForm (v : Axes t s r A → ℂ) : Prop :=
  (∀ i, v (inl (i, true)) = σ (conj (v (inl (i, false))))) ∧
  (∀ k, v (inr (inl k)) = σ (conj (v (inr (inl k))))) ∧
  ∀ a, conj (v (inr (inr a))) = v (inr (inr a))

theorem form_iff (hσ : Function.Involutive σ) (hconj : ∀ c, conj (σ c) = σ (conj c))
    (z : Fin n → ℂ) : x.realForm u σ z ↔ axesForm σ (e.onAxes σ z) := by
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun k ↦ ?_, fun a ↦ ?_⟩
    · have hp := h (e.letter (inl (i, false)))
      rw [e.pair] at hp
      cases u <;> simp [onAxes, dual, toggle, hp]
    · have hk := h (e.letter (inr (inl k)))
      rw [(e.compact k).2.1, ite_eq_left (e.compact k).1] at hk
      exact hk
    · have ha := h (e.letter (inr (inr a)))
      rw [(e.split a).2, ite_eq_right (by simp [(e.split a).1])] at ha
      exact ha.symm
  · rintro ⟨hp, hk, ha⟩ i
    obtain ⟨j, rfl⟩ := e.letter.surjective i
    rcases j with ⟨i, b⟩ | (k | a)
    · have he := hp i
      rw [e.mate]
      cases u
      · simp [onAxes, dual, toggle] at he
        have h := hσ.injective he
        cases b <;> simp [h]
      · simp [onAxes, dual, toggle] at he
        cases b <;> simp [he, hconj, hσ _]
    · rw [(e.compact k).2.1, ite_eq_left (e.compact k).1]
      exact hk k
    · rw [(e.split a).2, ite_eq_right (by simp [(e.split a).1])]
      exact (ha a).symm

end Layout

end BMSZ.Counting.Symmetric.Marked
