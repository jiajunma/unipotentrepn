import CombUnipotent.Theory.JAMSFlagCoordinates
import CombUnipotent.Theory.JAMSCharacterTransport
import CombUnipotent.Annihilator.CentreReduction
import CombUnipotent.Annihilator.TailCoordinates

/-! # The transported generators of the Verma ideal and the flag character -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting.Symmetric.Marked.Cartan Module

theorem linear_relation_iff {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ
    V] (B : Basis (Fin n) ℂ V) {l : List ℤ} (hl : l.length = n) (a : Family.linear.U n) :
    a ∈ matrixRelations n l ↔ linearModel B a ∈ Set.range (flagGenerator B l) := by
  have hlocal : ∀ (x : Family.linear.Lie n)
      (h : asEnd B x ∈ triangular B (Equiv.refl _)),
      linearModel B (ι ℂ x - algebraMap ℂ (Family.linear.U n) (Family.weight l x)) =
        flagGenerator B l ⟨asEnd B x, h⟩ := by
    intro x h
    rw [span_image_generator, linear_model_gen]
    unfold flagGenerator
    rw [linear_shift B hl x h]
    rfl
  constructor
  · intro ha
    obtain ⟨x, hx, rfl⟩ := ha
    have h := (end_triangular B x).mpr hx
    exact ⟨⟨asEnd B x, h⟩, (hlocal x h).symm⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx, he⟩ := borel_preimage B y
    have h := (end_triangular B x).mpr hx
    have hs : (⟨asEnd B x, h⟩ : triangular B (Equiv.refl _)) = y :=
      Subtype.ext he
    refine ⟨x, hx, ?_⟩
    apply (linearModel B).injective
    rw [hlocal x h, hs, hy]

theorem flag_character_unique {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ
    V] (B : Basis (Fin n) ℂ V) (l : List ℤ) :
    ∃! χ, onGenerator ((roots B (Equiv.refl _)).relations (flagWeight B l)) χ := by
  exact (roots B (Equiv.refl _)).centre_theorem.1 (flagWeight B l)

theorem flag_proper {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (B :
    Basis (Fin n) ℂ V) (l : List ℤ) :
    (roots B (Equiv.refl _)).relations (flagWeight B l) ≠ ⊤ := by
  exact (roots B (Equiv.refl _)).proper (flagWeight B l)

theorem matrix_verma_span (n : ℕ) (l : List ℤ) :
    Family.linear.verma n l = Submodule.span (Family.linear.U n) (matrixRelations n l) := by rfl

end BMSZ.Theory.Paper.JAMS.Family
