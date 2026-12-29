import CombUnipotent.Symmetric.MarkedOrdinary

/-! # Recovery of a linear parameter from the signs on the numbered real lines -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Equiv Sum Wreath.TypeD.Lines RealTorus
open scoped Classical ComplexConjugate

variable {n : ℕ} (x : Marked n)

def signAt (i : Fin n) (hi : x.partner i = i) : x.torus false :=
  ⟨fun j ↦ if j = i then -1 else 1, by
    intro j
    have he : x.partner j = i ↔ j = i := by
      calc
        x.partner j = i ↔ x.partner j = x.partner i := by rw [hi]
        _ ↔ _ := x.partner.injective.eq_iff
    simp only [he, Bool.false_eq_true, ite_false]
    split <;> simp⟩

theorem values_signAt (i : Fin n) (hi : x.partner i = i) (j : Fin n) :
    values (x.signAt i hi) j = if j = i then -1 else 1 := by
  by_cases h : j = i <;> simp [values, signAt, h]

def singleLetter (a : x.Singles) : Fin n := x.linearLayout.letter (inr (inr a))

theorem single_fixed (a : x.Singles) : x.partner (x.singleLetter a) = x.singleLetter a :=
  (x.linearLayout.split a).2

theorem fixed_single (i : Fin n) (hi : x.partner i = i) : ∃ a, x.singleLetter a = i := by
  obtain ⟨j, rfl⟩ := x.linearLayout.letter.surjective i
  rcases j with ⟨k, b⟩ | (k | a)
  · exact (x.linearLayout.moved k b hi).elim
  · exact isEmptyElim k
  · exact ⟨a, rfl⟩

theorem single_sign (a : x.Singles) :
    x.linearLayout.coordinateEquiv (signs _ _ _ (@Pi.mulSingle x.Singles (fun _ ↦ ℤˣ) _
      (fun j k ↦ Classical.propDecidable (j = k)) a (-1))) =
      x.signAt (x.singleLetter a) (x.single_fixed a) := by
  apply torus_ext
  intro i
  obtain ⟨j, rfl⟩ := x.linearLayout.letter.surjective i
  simp only [Layout.coordinate_apply, values_signAt, singleLetter, x.linearLayout.letter.injective.eq_iff]
  rcases j with ⟨k, b⟩ | (k | j)
  · cases b <;> simp [Layout.toggle, Layout.dual, eval, signs, splitSigns]
  · exact isEmptyElim k
  · by_cases h : j = a
    · subst j
      simp [Layout.toggle, Layout.dual, eval, signs, splitSigns]
    · simp [Layout.toggle, Layout.dual, eval, signs, splitSigns, h, Pi.mulSingle_eq_of_ne]

variable {w : Fin n → ℤ}

def Reads (f : Fin n → Bool) (γ : x.Ordinary false w) : Prop :=
  ∀ i (hi : x.partner i = i), γ.atWeight 0 (x.signAt i hi) = if f i then -1 else 1

theorem reads_iff (f : Fin n → Bool) (h : x.circleTest false w) (γ : x.Ordinary false w) :
    x.Reads f γ ↔ x.linearLayout.labels h γ = f ∘ x.singleLetter := by
  have hs (a : x.Singles) : γ.atWeight 0 (x.signAt _ (x.single_fixed a)) =
      if x.linearLayout.labels h γ a then -1 else 1 := by
    rw [← x.single_sign]
    exact x.linearLayout.labels_test h γ a
  constructor
  · intro he
    funext a
    have hv := he _ (x.single_fixed a)
    rw [hs] at hv
    rw [Function.comp_apply]
    cases h₁ : x.linearLayout.labels h γ a <;> cases h₂ : f (x.singleLetter a) <;>
      first | rfl | norm_num [h₁, h₂] at hv
  · intro he i hi
    obtain ⟨a, rfl⟩ := x.fixed_single i hi
    rw [hs, he, Function.comp_apply]

theorem unique_reads (f : Fin n → Bool) (h : x.circleTest false w) :
    ∃! γ : x.Ordinary false w, x.Reads f γ := by
  simp only [reads_iff _ _ h]
  let e := x.linearLayout.labels h
  exact ⟨e.symm (f ∘ x.singleLetter), e.apply_symm_apply _,
    fun _ he ↦ e.injective (he.trans (e.apply_symm_apply _).symm)⟩

end BMSZ.Counting.Symmetric.Marked
