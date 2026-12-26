import CombUnipotent.Specht.SignedPairing

/-! # Counting (7.10) for the signed permutation embedding -/

noncomputable section

namespace BMSZ.Counting.Matching
open Pieri
open OAI.Saxl Finset
open scoped Classical
variable {P Q R S : YoungDiagram} {a b n : ℕ}

open Equiv Paired SignedPerm
variable {I : Type} (e : Doubled I ≃ Fin n)

theorem signed_character [Fintype I] (b : Bool)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Perm (Fin n)) V) :
    characterSpace (if b then parity else 1) (ρ.comp (inclusion e)) =
      characterSpace (if b then epsilon (standard e) else 1)
        (ρ.comp (wreath (standard e)).subtype) := by
  have he (g : SignedPerm I) :
      (if b then epsilon (standard e) else 1) (wreathEquiv e g) =
        (if b then parity else 1 : SignedPerm I →* ℂ) g := by
    cases b
    · rfl
    · exact wreath_parity e g
  apply Submodule.ext
  intro v
  constructor
  · intro h s
    obtain ⟨g,rfl⟩ := (wreathEquiv e).surjective s
    rw [he]
    exact h g
  · intro h g
    rw [← he g]
    exact h (wreathEquiv e g)

theorem signed_branching [Fintype I] {t : ℕ} (f : Doubled I ≃ Fin (2*t))
    (b : Bool) (s : Tableau (2*t) P) :
    inducedMultiplicity (inclusion f) (if b then parity else 1) (spechtRep s) =
      if (if b then ∀ j, P.colLen j % 2 = 0 else EvenRows P) then 1 else 0 := by
  rw [inducedMultiplicity_eq,signed_character,← inducedMultiplicity_eq]
  cases b
  · exact pair_trivial (standard f) s
  · exact eq_7_10 (standard f) s

end BMSZ.Counting.Matching
