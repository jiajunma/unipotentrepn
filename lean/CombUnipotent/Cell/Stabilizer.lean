import CombUnipotent.Cell.Weights

/-! # The ordered induction and the actual stabilizer on the canonical coordinates -/

namespace BMSZ.Counting.Symbols
open Equiv Finset

noncomputable section
open scoped Classical

open DualPart.Weyl Wreath Wreath.Source

variable {b : Board} {m d : ℕ → ℕ} {N r : ℕ} {P Q : Pair}

open SignedPerm Paired Roots Sum

variable {V K H G : Type} [AddCommGroup V] [Module ℂ V] [Group K] [Group H] [Group G]

theorem trivial_range {φ : K →* G} {ψ : H →* G}
    (he : ∀ g, (∃ k, φ k = g) ↔ ∃ h, ψ h = g) (ρ : Representation ℂ G V) :
    inducedMultiplicity φ 1 ρ = inducedMultiplicity ψ 1 ρ := by
  have heq : characterSpace 1 (ρ.comp φ) = characterSpace 1 (ρ.comp ψ) := by
    ext v
    constructor
    · intro hv h
      obtain ⟨k,hk⟩ := (he (ψ h)).mpr ⟨h,rfl⟩
      change ρ (ψ h) v = (1:ℂ) • v
      rw [← hk]
      exact hv k
    · intro hv k
      obtain ⟨h,hh⟩ := (he (φ k)).mp ⟨k,rfl⟩
      change ρ (φ k) v = (1:ℂ) • v
      rw [← hh]
      exact hv h
  rw [inducedMultiplicity_eq,inducedMultiplicity_eq,heq]

abbrev Stab (b : Board) (m : ℕ → ℕ) (p N : ℕ) := stabilizer (coords b m p N)

theorem stab_mult (b : Board) (m : ℕ → ℕ) (p N : ℕ)
    (ρ : Representation ℂ (SignedPerm (source b m N).K) V) :
    inducedMultiplicity (source b m N).incl (source b m N).χ ρ =
    inducedMultiplicity (Stab b m p N).subtype 1 ρ := by
  rw [source_one]
  apply trivial_range
  intro g
  rw [← coords_range b m p]
  exact ⟨fun hg ↦ ⟨⟨g,hg⟩,rfl⟩,by rintro ⟨w,rfl⟩; exact w.prop⟩

theorem multiplicity_stab (b : Board) (m : ℕ → ℕ) (p N : ℕ) {a c : ℕ}
    (e : Fin a ⊕ Fin c ≃ (source b m N).K) (u : Nat.Partition a) (v : Nat.Partition c) :
    multiplicity b m N (OAI.Saxl.partitionDiagram u,OAI.Saxl.partitionDiagram v) =
    inducedMultiplicity (Stab b m p N).subtype 1 (Wreath.label e u v) := by
  exact (mult_label _ e u v).trans (stab_mult b m p N _)

theorem zero_coord (b : Board) (m : ℕ → ℕ) (p N : ℕ) :
    (∃ i, coords b m p N i = 0) ↔ 0 < b.k := by
  induction N with
  | zero =>
    constructor
    · rintro ⟨i,_⟩
      change Doubled (Fin 0) ⊕ Fin b.k at i
      cases i with
      | inl i => exact Fin.elim0 i.1
      | inr i => exact (Nat.zero_le i.val).trans_lt i.isLt
    · exact fun hk ↦ ⟨Sum.inr (⟨0,hk⟩ : Fin b.k),rfl⟩
  | succ N ih =>
    rw [← ih]
    constructor
    · rintro ⟨i,hi⟩
      change (source b m N).K ⊕ Fin (m N) at i
      cases i with
      | inl j => exact ⟨j,hi⟩
      | inr j => exact ((value_pos p N).ne' hi).elim
    · rintro ⟨i,hi⟩
      exact ⟨Sum.inl i,hi⟩

theorem odd_stabilizer (b : Board) (m : ℕ → ℕ) (p N : ℕ) :
    (∃ g ∈ Stab b m p N, parity g = -1) ↔ 0 < b.k := by
  rw [← zero_coord b m p N]
  constructor
  · rintro ⟨g,hg,h⟩
    by_contra! hn
    have he := mem_even.mp (stabilizer_even hn hg)
    rw [h] at he
    norm_num at he
  · rintro ⟨i,hi⟩
    refine ⟨SignedPerm.flip i,?_,parity_flip _⟩
    intro j
    by_cases hj : j = i
    · subst j
      simp [SignedPerm.flip,hi]
    · simp [SignedPerm.flip,hj]

end

end BMSZ.Counting.Symbols
