import CombUnipotent.Specht.LineBlocks
import CombUnipotent.CountingProof.PairedPerm

/-! # Tests against the trivial and sign-change characters of the ambient signed group -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm Paired OAI.Saxl

variable {I : Type} [Fintype I]

def project : SignedPerm I →* Perm I where
  toFun g := g.π
  map_one' := rfl
  map_mul' _ _ := rfl

def barSign {n : ℕ} : SignedPerm (Fin n) →* ℂ := signC.comp project

theorem eta_test (p : Bool) :
    inducedMultiplicity (H I).subtype eta (characterLine (power p)) =
    if Fintype.card I = 0 then 1 else 0 := by
  rw [line_mult]
  have he : (power p).comp (H I).subtype = eta ↔ Fintype.card I = 0 := by
    rw [Fintype.card_eq_zero_iff]
    constructor
    · intro h
      refine ⟨fun i ↦ ?_⟩
      let k : H I := ⟨negatePair i,negate_mem i⟩
      have hh : power p k.val = -1 :=
        (DFunLike.congr_fun h k).trans (eta_negate i)
      cases p <;> norm_num [mem_even.mp (H_le k.prop)] at hh
    · intro h
      apply MonoidHom.ext
      intro g
      change power p g.val = _
      cases p <;> simp [eta_apply,mem_even.mp (H_le g.prop)]
  simp only [he]

theorem column_test (n : ℕ) (p : Bool) :
    inducedMultiplicity (MonoidHom.id (SignedPerm (Fin n))) barSign
      (characterLine (power p)) = if n ≤ 1 ∧ (p = false ∨ n = 0) then 1 else 0 := by
  rw [line_mult,MonoidHom.comp_id]
  have he : power p = (barSign (n := n)) ↔ n ≤ 1 ∧ (p = false ∨ n = 0) := by
    constructor
    · intro h
      constructor
      · by_contra! hn
        let i : Fin n := ⟨0,by omega⟩
        let j : Fin n := ⟨1,hn⟩
        have hij : i ≠ j := by simp [i,j]
        have h' := DFunLike.congr_fun h (permute (Equiv.swap i j))
        cases p <;> norm_num [barSign,project,Perm.sign_swap hij] at h'
      · by_cases hn : n = 0
        · exact Or.inr hn
        left
        have h' := DFunLike.congr_fun h (SignedPerm.flip (⟨0,by omega⟩ : Fin n))
        cases p
        · rfl
        · rw [power_true,parity_flip] at h'
          change (-1 : ℂ) = signC (1 : Perm (Fin n)) at h'
          norm_num at h'
    · rintro ⟨hn,h⟩
      refine MonoidHom.ext fun g ↦ ?_
      have hp : g.π = 1 := by
        apply Equiv.ext
        intro i
        apply Fin.ext
        omega
      change power p g = signC g.π
      rw [hp,map_one]
      rcases h with rfl|rfl
      · rfl
      cases p <;> simp [parity_apply]
  simp only [he]

/-- Only the $c$-block changes between the printed and corrected formulas. -/
def rowSub (I : Type) [Fintype I] (prime : Bool) : Subgroup (SignedPerm I) :=
  if prime then even I else ⊤

theorem row_test (prime p : Bool) :
    inducedMultiplicity (rowSub I prime).subtype 1 (characterLine (power p)) =
    if prime = true ∨ p = false ∨ Fintype.card I = 0 then 1 else 0 := by
  rw [line_mult]
  have he : (power p).comp (rowSub I prime).subtype = 1 ↔
      prime = true ∨ p = false ∨ Fintype.card I = 0 := by
    constructor
    · intro h
      by_contra! hh
      obtain ⟨hp,hq,hn⟩ := hh
      obtain ⟨i⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hn)
      simp only [Bool.not_eq_true] at hp
      simp only [Bool.not_eq_false] at hq
      subst prime p
      have h' := DFunLike.congr_fun h ⟨SignedPerm.flip i,Subgroup.mem_top _⟩
      change parity (SignedPerm.flip i) = 1 at h'
      norm_num at h'
    · intro h
      refine MonoidHom.ext fun g ↦ ?_
      change power p g.val = 1
      rcases h with rfl|rfl|h
      · cases p
        · rfl
        · exact g.prop
      · rfl
      have := Fintype.card_eq_zero_iff.mp h
      cases p <;> simp [parity_apply]
  simp only [he]

end BMSZ.Counting.Wreath
