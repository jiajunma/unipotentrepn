import CombUnipotent.Theory.SiegelPropagationRoots

/-! # Closure under lowering words -/

noncomputable section

namespace BMSZ.Theory.SiegelPropagation
open scoped Matrix Matrix.Norms.Operator Classical ComplexConjugate
open Module MeasureTheory SiegelGenerator SiegelProper SiegelJet
open SiegelPolynomial SiegelHighest
open scoped ContDiff
open SiegelInfinitesimal

variable {m n : ℕ} {b : Bool} {Q : Form (Fin m) b}
  {f g : H Q → ℂ}

variable {P : Mat m → ℂ} {X Y Z : Mat m}

variable {s : Bool} {V : Submodule ℂ (H Q → ℂ)}
  {i j : Fin m} {μ : Fin m → ℂ}

/-- Words in the strictly lower generators of the right action. -/
inductive Word (f : H Q → ℂ) : (H Q → ℂ) → Prop
  | start : Word f f
  | next {i j : Fin m} (lt : i < j) {g} (hg : Word f g) : Word f (A Q true j i g)

def strings (f : H Q → ℂ) := Submodule.span ℂ {g | Word f g}

theorem Word.mem (h : Word f g) : g ∈ strings f := Submodule.subset_span h

theorem start (f : H Q → ℂ) : f ∈ strings f := Word.start.mem

theorem Word.holomorphic (h : Word f g) (e : f ∈ Holomorphic Q) :
    g ∈ Holomorphic Q := by
  cases h with
  | start => exact e
  | next _ _ => exact SiegelInfinitesimal.holomorphic _ _ _ _

theorem within (d : Differential true V) (h : f ∈ V) : strings f ≤ V := by
  apply Submodule.span_le.mpr
  intro g hg
  change Word f g at hg
  induction hg with
  | start => exact h
  | next _ _ ih => exact d _ (root_skew _ _ _ _) _ ih

theorem lower (h : i < j) (hg : g ∈ strings f) :
    A Q true j i g ∈ strings f := by
  suffices strings f ≤ (strings f).comap (A Q true j i) from this hg
  apply Submodule.span_le.mpr
  exact fun _ hw ↦ (Word.next h hw).mem

theorem Peak.derivative (hp : Peak true μ f) (hx : Q.sharp X = -X) :
    D Q true X f ∈ strings f := by
  apply span _ hx
  intro i j
  rcases lt_trichotomy i j with hij|rfl|hij
  · rw [hp.2 i j hij]
    exact (strings f).zero_mem
  · rw [hp.1]
    exact (strings f).smul_mem _ (start f)
  exact lower hij (start f)

theorem Word.derivative (h : Word f g) (hu : Q.Jᴴ = Q.T) (hf : f ∈ Holomorphic Q)
    (hp : Peak true μ f) (hx : Q.sharp X = -X) : D Q true X g ∈ strings f := by
  induction h generalizing X with
  | start => exact hp.derivative hx
  | @next i j lt z hz ih =>
    have he := D.bracket hu true (hz.holomorphic hf) hx (root_skew Q true j i)
    unfold A
    rw [sub_eq_iff_eq_add.mp he]
    exact (strings f).add_mem (ih (SiegelInfinitesimal.skew _ hx (root_skew _ _ _ _)))
      (lower lt (ih hx))

theorem Peak.differential (hp : Peak true μ f) (hu : Q.Jᴴ = Q.T)
    (hf : f ∈ Holomorphic Q) : Differential true (strings f) := by
  intro X hx
  suffices strings f ≤ (strings f).comap (D Q true X) from fun _ hg ↦ this hg
  apply Submodule.span_le.mpr
  exact fun _ hw ↦ Word.derivative hw hu hf hp hx

end BMSZ.Theory.SiegelPropagation
