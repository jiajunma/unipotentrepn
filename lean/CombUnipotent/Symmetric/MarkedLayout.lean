import CombUnipotent.Symmetric.MarkedNormal
import CombUnipotent.Cartans.RealParameterFamily

/-!
# Numbering the axes of a type A Cartan torus

A real general linear pair uses the two conjugate eigenlines. For a unitary
pair the second line has the inverse conjugate eigenvalue. We number the
actual axes of the real torus model and specify all compact and split singles.
-/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Equiv Sum Paired Wreath.TypeD.Lines
open scoped Classical

variable {n : ℕ} (x : Marked n)

/-- The linear case has only split singles. The unitary case has only
compact singles, ordered according to their Hermitian signs. -/
structure Layout (u : Bool) (t s r : ℕ) (A : Type) where
  letter : Axes t s r A ≃ Fin n
  pair (i : Fin t) : x.partner (letter (inl (i, false))) = letter (inl (i, true))
  compact (k : Fin s ⊕ Fin r) :
    u = true ∧ x.partner (letter (inr (inl k))) = letter (inr (inl k)) ∧
      x.plus (letter (inr (inl k))) = k.isRight
  split (a : A) : u = false ∧ x.partner (letter (inr (inr a))) = letter (inr (inr a))

abbrev Singles := Fin x.profile.c ⊕ Fin x.profile.d

def coordinates : Doubled (Fin x.profile.t) ⊕ x.Singles ≃ Fin n :=
  (sumAssoc _ _ _).symm.trans (x.number.trans x.letters)

theorem pair_coordinates (i : Fin x.profile.t) :
    x.partner (x.coordinates (inl (i, false))) = x.coordinates (inl (i, true)) := by
  change x.partner (x.letters (x.number (inl (inl (i, false))))) = _
  rw [partner_read, ← number_other]
  rfl

theorem fixed_coordinates (a : x.Singles) :
    x.partner (x.coordinates (inr a)) = x.coordinates (inr a) := by
  simp only [coordinates, trans_apply, partner_read, ← number_other]
  cases a <;> rfl

theorem plus_coordinates (a : x.Singles) : x.plus (x.coordinates (inr a)) = a.isRight := by
  simp only [coordinates, trans_apply, plus_read, number_color]
  cases a <;> rfl

def linearLayout : x.Layout false x.profile.t 0 0 x.Singles where
  letter := (sumCongr (Equiv.refl _) (emptySum _ _)).trans x.coordinates
  pair := x.pair_coordinates
  compact k := isEmptyElim k
  split a := ⟨rfl, x.fixed_coordinates a⟩

theorem linear_mark (a : x.Singles) :
    x.plus (x.linearLayout.letter (inr (inr a))) = a.isRight :=
  x.plus_coordinates a

def unitaryLayout : x.Layout true x.profile.t x.profile.c x.profile.d Empty where
  letter := (sumCongr (Equiv.refl _) (sumEmpty _ _)).trans x.coordinates
  pair := x.pair_coordinates
  compact k := ⟨rfl, x.fixed_coordinates k, x.plus_coordinates k⟩
  split a := isEmptyElim a

namespace Layout

variable {x} {t s r : ℕ} {A : Type} {u : Bool} (e : x.Layout u t s r A)

theorem mate (i : Fin t) (b : Bool) :
    x.partner (e.letter (inl (i, b))) = e.letter (inl (i, !b)) := by
  cases b
  · exact e.pair i
  · rw [← e.pair, x.twice]
    rfl

theorem moved (i : Fin t) (b : Bool) :
    x.partner (e.letter (inl (i, b))) ≠ e.letter (inl (i, b)) := by
  rw [e.mate, Ne, e.letter.injective.eq_iff]
  cases b <;> simp

end Layout

end BMSZ.Counting.Symmetric.Marked
